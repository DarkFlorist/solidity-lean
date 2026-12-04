import SolidCore.Solidity.InlineYul

open SolidCore.Solidity.InlineYul
open SolidCore.Solidity.Shared (wordModulus)

def limbs : List Stmt :=
  [.declare "mm" (.mulmod (.read (.external 0)) (.read (.external 1)) (.bitNot (.literal 0))),
   .assign (.external 3) (.binary .mul (.read (.external 0)) (.read (.external 1))),
   .assign (.external 2) (.binary .sub
      (.binary .sub (.read (.local "mm")) (.read (.external 3)))
      (.binary .lt (.read (.local "mm")) (.read (.external 3))))]

def agrees (a b : Nat) : Bool :=
  match run limbs #[a, b, 0, 0] with
  | .ok (.normal values _) => values == #[a, b, a * b / wordModulus, a * b % wordModulus]
  | _ => false

#guard agrees 0 0
#guard agrees 13 17
#guard agrees (2 ^ 128) (2 ^ 128)
#guard agrees (wordModulus - 1) (wordModulus - 1)
#guard agrees (wordModulus - 2) (wordModulus - 3)
#guard match run [.assign (.external 0) (.mulmod (.literal 2) (.literal 3) (.literal 0))] #[99] with
  | .ok (.normal value _) => value == #[0]
  | _ => false
#guard match run [.assign (.external 1) (.literal 3)] #[99] with
  | .error (.unknownExternal 1) => true
  | _ => false
#guard match run [.declare "x" (.literal 1), .assign (.local "x") (.literal 2)] #[99] with
  | .ok (.normal value _) => value == #[99]
  | _ => false


#guard match run [.mstore (.literal 0) (.literal 0x4e487b71), .mstore (.literal 32) (.literal 17), .revert (.literal 28) (.literal 36)] #[] with
  | .ok (.reverted bytes) => bytes == [0x4e, 0x48, 0x7b, 0x71] ++ List.replicate 31 0 ++ [17]
  | _ => false

#guard match run [.mstore (.literal 33) (.literal 7)] #[] with
  | .error (.memoryBounds 64 64) => true
  | _ => false

#guard match run [.mstore (.literal 1) (.literal 7)] #[] { scratch := [42, 43] } with
  | .ok (.normal _ memory) => memory.scratch == [42] ++ List.replicate 31 0 ++ [7]
  | _ => false

private def temporaryBlock : Block :=
  { externals := ["output"]
    body :=
      [.declare "ptr" (.mload (.literal 0x40)),
       .mstore (.binary .add (.read (.local "ptr")) (.literal 32)) (.literal 0x1200),
       .assign (.external 0)
         (.mload (.binary .add (.read (.local "ptr")) (.literal 33)))] }

#guard match temporaryBlock.check with
  | .ok _ => true
  | _ => false

#guard match run temporaryBlock.body #[0] { freePointer := 0xc0 } with
  | .ok (.normal words memory) =>
      words == #[0x120000] && memory.scratch.isEmpty &&
      match run [.assign (.external 0) (.mload (.literal 0xe0))] #[0] memory with
      | .ok (.normal observed _) => observed == #[0x1200]
      | _ => false
  | _ => false

#guard match run [.assign (.external 0) (.mload (.literal 0x80))] #[0]
    { freePointer := 0xc0 } with
  | .error (.memoryBounds 0x80 32) => true
  | _ => false

private def bufferedCall : List Stmt :=
  [.mstore (.literal 0) (.literal 0x1234),
   .mstore (.literal 0x80) (.literal 0x42),
   .assign (.external 0)
     (.staticcall .gas (.literal 5) (.literal 0x80) (.literal 32) (.literal 0) (.literal 32))]

private def testHost : Host (StateM (List CallRequest)) :=
  { gas := pure 123
    call := fun request => do
      modify (request :: ·)
      pure { success := false, output := [0xab] }
    code := fun _ => pure []
    create := fun _ => pure { address := 0, returndata := [] }
    log := fun _ _ => pure () }

#guard match (runWith testHost bufferedCall #[1]).run [] with
  | (.ok (.normal bindings memory), [request]) =>
      bindings == #[0] && request.gas == 123 && request.target == 5 &&
      request.input == List.replicate 31 0 ++ [0x42] &&
      memory.scratch == [0xab] ++ List.replicate 29 0 ++ [0x12, 0x34]
  | _ => false

#guard match (runWith testHost
    [.assign (.external 0)
      (.staticcall .gas (.literal 5) (.literal 0) (.literal 0) (.literal 128) (.literal 32))]
    #[0] { freePointer := 0xc0 }).run [] with
  | (.error (.memoryBounds 128 32), []) => true
  | _ => false

#guard match (runWith { testHost with address := 2 ^ 160 + 42, calldata := [1, 2, 3] }
    [.assign (.external 0) .address,
     .assign (.external 1) .calldatasize,
     .assign (.external 2) (.calldataload (.literal 1)),
     .assign (.external 3) (.calldataload (.literal (2 ^ 256 - 1)))]
    #[0, 0, 0, 0]).run [] with
  | (.ok (.normal bindings _), []) =>
      bindings == #[42, 3, 0x0203 * 256 ^ 30, 0]
  | _ => false

private def typedBuffer : Memory :=
  { freePointer := 0xc0
    allocated := [(0x80, List.replicate 31 0 ++ [2, 0x12, 0x34] ++ List.replicate 30 0)] }

#guard match typedBuffer.readBytes 0xa0 2 with
  | .ok bytes => bytes == [0x12, 0x34]
  | _ => false

#guard match typedBuffer.writeWord 0xa0 17 with
  | .ok memory =>
      match memory.readWord 0xa0 with
      | .ok 17 => true
      | _ => false
  | _ => false

#guard match run
    [.mcopy (.literal 0xa1) (.literal 0xa0) (.literal 2),
     .mstore8 (.literal 0xa0) (.literal 0x104),
     .returnBytes (.literal 0xa0) (.literal 3)] #[] typedBuffer with
  | .ok (.returned [4, 0x12, 0x34]) => true
  | _ => false

private def bubbleFailure : Block :=
  { externals := ["success"]
    body :=
      [.assign (.external 0)
         (.call .gas (.literal 9) (.literal 19) (.literal 0) (.literal 0) (.literal 0) (.literal 0)),
       .ifThen (.isZero (.read (.external 0)))
         [.declare "size" .returndatasize,
          .returndataCopy (.literal 0x80) (.literal 0) (.read (.local "size")),
          .revert (.literal 0x80) (.read (.local "size"))],
       .revert (.literal 0) (.literal 0)] }

#guard match bubbleFailure.check, (runWith testHost bubbleFailure.body #[1]).run [] with
  | .ok _, (.ok (.reverted [0xab]), [request]) =>
      request.target == 9 && request.kind == .call 19 && request.input.isEmpty
  | _, _ => false

#guard match run
    [.declare "outer" (.literal 1),
     .ifThen (.literal 1) [.declare "inner" (.literal 7), .assign (.local "outer") (.read (.local "inner"))],
     .assign (.external 0) (.read (.local "outer"))] #[0] with
  | .ok (.normal bindings _) => bindings == #[7]
  | _ => false

#guard match run [.returndataCopy (.literal 0) (.literal 1) (.literal 0)] #[] with
  | .error .returndataBounds => true
  | _ => false


#guard match (runWith { testHost with calldata := [0x12, 0x34, 0x56] }
    [.declare "ptr" (.mload (.literal 0x40)),
     .calldataCopy (.read (.local "ptr")) (.literal 1) (.literal 4),
     .assign (.external 0)
       (.delegatecall .gas (.literal 0xbeef) (.read (.local "ptr")) (.literal 4)
         (.literal 0) (.literal 0)),
     .returndataCopy (.read (.local "ptr")) (.literal 0) .returndatasize,
     .revert (.read (.local "ptr")) .returndatasize] #[1]).run [] with
  | (.ok (.reverted [0xab]), [request]) =>
      request.kind == .delegatecall && request.target == 0xbeef &&
      request.input == [0x34, 0x56, 0, 0]
  | _ => false

#guard
  let selector := 0x08c379a0 * 256 ^ 28
  let message := 0x4d756c746963616c6c333a2063616c6c206661696c6564000000000000000000
  match run
      [.mstore (.literal 0) (.literal selector),
       .mstore (.literal 4) (.literal 32),
       .mstore (.literal 0x24) (.literal 23),
       .mstore (.literal 0x44) (.literal message),
       .revert (.literal 0) (.literal 0x84)] #[] with
  | .ok (.reverted bytes) =>
      bytes == [0x08, 0xc3, 0x79, 0xa0] ++ List.replicate 31 0 ++ [32] ++
        List.replicate 31 0 ++ [23] ++ "Multicall3: call failed".toList.map Char.toNat ++
        List.replicate 41 0
  | _ => false
