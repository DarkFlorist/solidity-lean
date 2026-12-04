import SolidCore.Solidity.ABI

open SolidCore.Solidity
open Source

private def checksWrite (input : Word) : Bool :=
  let context := Context.empty
  let runtime := (Runtime.ofState State.empty).declareLocal "value" (.word input)
  let assembly : InlineYul.Block :=
    { externals := ["value"]
      body := [.assign (.external 0) (.binary .add (.read (.external 0)) (.literal 1))] }
  match SolI.runFromContext 1 context (Stmt.eval 1 [] context runtime (.inlineYul assembly)) with
  | .ok (.normal updated) =>
      match updated.lookupLocal? "value" with
      | some (.word word) => word == (input + 1) % Shared.wordModulus
      | _ => false
  | _ => false

#guard checksWrite 17
#guard checksWrite (Shared.wordModulus - 1)

private def checksPanicBytes : Bool :=
  let context := Context.empty
  let runtime := (Runtime.ofState State.empty).declareLocal "code" (.word 0x11)
  let assembly : InlineYul.Block :=
    { externals := ["code"]
      body := [.mstore (.literal 0) (.literal 0x4e487b71), .mstore (.literal 32) (.read (.external 0)), .revert (.literal 28) (.literal 36)] }
  match SolI.runFromContext 1 context (Stmt.eval 1 [] context runtime (.inlineYul assembly)) with
  | .ok (.reverted _ (.raw bytes)) =>
      bytes == [0x4e, 0x48, 0x7b, 0x71] ++ List.replicate 31 0 ++ [0x11]
  | _ => false

#guard checksPanicBytes

private def checksReadOnlyBool : Bool :=
  let context := Context.empty
  let runtime := (Runtime.ofState State.empty).declareLocal "flag" (.word 1)
  let runtime := runtime.declareLocal "word" (.word 0)
  let assembly : InlineYul.Block :=
    { externals := ["flag", "word"]
      body := [.assign (.external 1) (.isZero (.isZero (.read (.external 0))))] }
  match SolI.runFromContext 1 context (Stmt.eval 1 [] context runtime (.inlineYul assembly)) with
  | .ok (.normal updated) =>
      match updated.lookupLocal? "flag", updated.lookupLocal? "word" with
      | some (.word 1), some (.word 1) => true
      | _, _ => false
  | _ => false

#guard checksReadOnlyBool

private def checksTemporaryMemory : Bool :=
  let context := Context.empty
  let runtime := (Runtime.ofState State.empty).declareLocal "output" (.word 0)
  let runtime := { runtime with nextMemoryByte := 0xc0 }
  let assembly : InlineYul.Block :=
    { externals := ["output"]
      body :=
        [.declare "ptr" (.mload (.literal 0x40)),
         .mstore (.read (.local "ptr")) (.literal 42),
         .assign (.external 0) (.mload (.read (.local "ptr")))] }
  match SolI.runFromContext 1 context (Stmt.eval 1 [] context runtime (.inlineYul assembly)) with
  | .ok (.normal updated) =>
      match updated.lookupLocal? "output" with
      | some (.word word) =>
          word == 42 && updated.nextMemoryByte == 0xc0 &&
          updated.scratch.isEmpty && updated.yulTemporaryMemory.lookup 0xdf == some 42
      | _ => false
  | _ => false

#guard checksTemporaryMemory

private def checksModExp : Bool :=
  let context := { Context.empty with gasleft := 100000 }
  let runtime := (Runtime.ofState State.empty).declareLocal "success" (.word 0)
  let assembly : InlineYul.Block :=
    { externals := ["success"]
      body :=
        [.mstore (.literal 0x80) (.literal 32),
         .mstore (.literal 0xa0) (.literal 32),
         .mstore (.literal 0xc0) (.literal 32),
         .mstore (.literal 0xe0) (.literal 2),
         .mstore (.literal 0x100) (.literal 10),
         .mstore (.literal 0x120) (.literal 17),
         .assign (.external 0)
           (.staticcall .gas (.literal 5) (.literal 0x80) (.literal 192) (.literal 0) (.literal 32))] }
  match SolI.runFromContext 4 context (Stmt.eval 1 [] context runtime (.inlineYul assembly)) with
  | .ok (.normal updated) =>
      match updated.lookupLocal? "success", updated.state.externalInteractions with
      | some (.word 1), [.lowLevelCall call] =>
          call.target == 5 && call.gas? == some 100000 && updated.loadScratchWord 0 == 4
      | _, _ => false
  | _ => false

#guard checksModExp

private def checksBytesArgument : Bool :=
  let context := { Context.empty with gasleft := 100000 }
  let (runtime, data) := (Runtime.ofState State.empty).allocMemory (.bytes [0x12, 0x34, 0x56])
  let runtime := runtime.declareLocal "data" data
  let runtime := runtime.declareLocal "alias" data
  let runtime := runtime.declareLocal "success" (.word 0)
  let assembly : InlineYul.Block :=
    { externals := ["data", "alias", "success"]
      body :=
        [.assign (.external 2)
           (.staticcall .gas (.literal 4)
             (.binary .add (.read (.external 1)) (.literal 32))
             (.mload (.read (.external 0))) (.literal 0) (.literal 32))] }
  match SolI.runFromContext 4 context (Stmt.eval 1 [] context runtime (.inlineYul assembly)) with
  | .ok (.normal updated) =>
      match updated.lookupLocal? "success", updated.state.externalInteractions with
      | some (.word 1), [.lowLevelCall call] =>
          call.calldata == [0x12, 0x34, 0x56] && updated.scratch == call.calldata
      | _, _ => false
  | _ => false

#guard checksBytesArgument

private def checksYulCall : Bool :=
  let context := { Context.empty with gasleft := 100000 }
  let runtime := (Runtime.ofState State.empty).declareLocal "success" (.word 1)
  let assembly : InlineYul.Block :=
    { externals := ["success"]
      body :=
        [.assign (.external 0)
          (.call .gas (.literal 0xbeef) (.literal 19) (.literal 0) (.literal 0) (.literal 0) (.literal 0))] }
  match SolI.runFromContext 4 context (Stmt.eval 1 [] context runtime (.inlineYul assembly)) with
  | .ok (.normal updated) =>
      match updated.lookupLocal? "success", updated.state.externalInteractions with
      | some (.word 0), [.lowLevelCall call] =>
          call.kind == .call && call.target == 0xbeef && call.value == 19 && call.gas? == some 100000
      | _, _ => false
  | _ => false

#guard checksYulCall

private def checksYulCallBubble : Bool :=
  let context := Context.empty
  let response := [0xab, 0xcd, 0xef]
  let responder := responderOfResults
    [{ kind := .call, target := 0xbeef, calldata := [0x55], success := false,
       output := response }] []
  let (runtime, data) := (Runtime.ofState State.empty).allocMemory (.bytes [0x55])
  let runtime := runtime.declareLocal "data" data
  let assembly : InlineYul.Block :=
    { externals := ["data"]
      body :=
        [.declare "success"
          (.call .gas (.literal 0xbeef) (.literal 0)
            (.binary .add (.read (.external 0)) (.literal 32))
            (.mload (.read (.external 0))) (.literal 0) (.literal 32)),
         .ifThen (.isZero (.read (.local "success")))
           [.declare "ptr" (.mload (.literal 0x40)),
            .returndataCopy (.read (.local "ptr")) (.literal 0) .returndatasize,
            .revert (.read (.local "ptr")) .returndatasize]] }
  match SolI.runWith responder (Stmt.eval 1 [] context runtime (.inlineYul assembly)) with
  | .ok (.reverted updated (.raw bytes)) =>
      bytes == response && updated.returndata == response
  | _ => false

#guard checksYulCallBubble

private def checksBytesWriteback : Bool :=
  let context := Context.empty
  let (runtime, data) := (Runtime.ofState State.empty).allocMemory (.bytes [1, 2, 3])
  let runtime := runtime.declareLocal "data" data
  let runtime := runtime.declareLocal "alias" data
  let runtime := runtime.declareLocal "word" (.word 0)
  let assembly : InlineYul.Block :=
    { externals := ["data", "alias"]
      body :=
        [.mcopy (.binary .add (.read (.external 0)) (.literal 33))
                (.binary .add (.read (.external 1)) (.literal 32)) (.literal 2),
         .mstore8 (.binary .add (.read (.external 1)) (.literal 32)) (.literal 0x104),
         .mstore (.read (.external 0)) (.literal 2)] }
  let readback : InlineYul.Block :=
    { externals := ["alias", "word"]
      body :=
        [.assign (.external 1) (.mload (.binary .add (.read (.external 0)) (.literal 32)))] }
  match SolI.runFromContext 1 context
      (Stmt.eval 4 [] context runtime (.block [.inlineYul assembly, .inlineYul readback])) with
  | .ok (.normal updated) =>
      match updated.derefMemoryValue data, updated.lookupLocal? "word" with
      | .ok (.bytes [4, 1]), some (.word word) =>
          word == bytesToWordBE ([4, 1, 2] ++ List.replicate 29 0)
      | _, _ => false
  | _ => false

#guard checksBytesWriteback

private def checksConstructorReturn : Bool :=
  let context := { Context.empty with construction := true }
  let (runtime, data) := (Runtime.ofState State.empty).allocMemory (.bytes [0xab, 0xcd, 0xef])
  let runtime := runtime.declareLocal "data" data
  let assembly : InlineYul.Block :=
    { externals := ["data"]
      body :=
        [.declare "length" (.mload (.read (.external 0))),
         .mstore8 (.binary .add (.read (.external 0)) (.literal 31)) (.literal 0),
         .returnBytes (.binary .add (.read (.external 0)) (.literal 31))
            (.binary .add (.read (.local "length")) (.literal 1))] }
  match SolI.runFromContext 1 context (Stmt.eval 1 [] context runtime (.inlineYul assembly)) with
  | .ok (.constructorReturned _ [0, 0xab, 0xcd, 0xef]) => true
  | _ => false

#guard checksConstructorReturn

private def checksNativeCreation (success : Bool) : Bool :=
  let context := { Context.empty with accountCodes := [(0x12, [0x10, 0x20, 0x30])] }
  let initCode := [0x20, 0x30, 0, 0]
  let address := if success then 0xbeef else 0
  let output := if success then [] else [0xfa, 0x17]
  let responder := responderOfResults []
    [{ contractName := "#yul.create", constructorArgs := initCode,
       value := 0, salt? := some 42, success, address, output }]
  let (runtime, data) := (Runtime.ofState State.empty).allocMemory (.bytes [0, 0, 0, 0])
  let runtime := runtime.declareLocal "data" data
  let runtime := runtime.declareLocal "deployed" (.word 0)
  let runtime := runtime.declareLocal "size" (.word 0)
  let payload := InlineYul.Expr.binary .add (.read (.external 0)) (.literal 32)
  let assembly : InlineYul.Block :=
    { externals := ["data", "deployed", "size"]
      body :=
        [.extcodecopy (.literal 0x12) payload (.literal 1) (.literal 4),
         .assign (.external 1) (.create2 (.literal 0) payload (.literal 4) (.literal 42)),
         .assign (.external 2) .returndatasize] }
  match SolI.runWith responder (Stmt.eval 1 [] context runtime (.inlineYul assembly)) with
  | .ok (.normal updated) =>
      match updated.lookupLocal? "deployed", updated.lookupLocal? "size",
          updated.derefMemoryValue data, updated.state.externalInteractions with
      | some (.word deployed), some (.word size), .ok (.bytes copied), [.contractCreation result] =>
          deployed == address && size == output.length && copied == initCode &&
          result.constructorArgs == initCode && result.salt? == some 42
      | _, _, _, _ => false
  | _ => false

#guard checksNativeCreation true
#guard checksNativeCreation false

private def checksNativeContextReads : Bool :=
  let context := { Context.empty with self := 0xbeef, calldata := [0x12, 0x34, 0x56] }
  let runtime := (Runtime.ofState State.empty).declareLocal "self" (.word 0)
  let runtime := runtime.declareLocal "size" (.word 0)
  let runtime := runtime.declareLocal "word" (.word 0)
  let assembly : InlineYul.Block :=
    { externals := ["self", "size", "word"]
      body :=
        [.assign (.external 0) .address,
         .assign (.external 1) .calldatasize,
         .assign (.external 2) (.calldataload (.literal 1))] }
  match SolI.runFromContext 1 context (Stmt.eval 1 [] context runtime (.inlineYul assembly)) with
  | .ok (.normal updated) =>
      match updated.lookupLocal? "self", updated.lookupLocal? "size",
          updated.lookupLocal? "word" with
      | some (.word address), some (.word size), some (.word word) =>
          address == 0xbeef && size == 3 && word == 0x3456 * 256 ^ 30
      | _, _, _ => false
  | _ => false

#guard checksNativeContextReads

private def checksNativeDelegatecall : Bool :=
  let calldata := [0x12, 0x34, 0x56]
  let context := { Context.empty with calldata }
  let response := [0xde, 0xad]
  let responder := responderOfResults
    [{ kind := .delegatecall, target := 0xbeef, calldata, success := false,
       output := response }] []
  let runtime := Runtime.ofState State.empty
  let ptr := InlineYul.Expr.read (.local "ptr")
  let assembly : InlineYul.Block :=
    { externals := []
      body :=
        [.declare "ptr" (.mload (.literal 0x40)),
         .calldataCopy ptr (.literal 0) .calldatasize,
         .declare "success" (.delegatecall .gas (.literal 0xbeef) ptr .calldatasize
           (.literal 0) (.literal 0)),
         .ifThen (.isZero (.read (.local "success")))
           [.returndataCopy ptr (.literal 0) .returndatasize,
            .revert ptr .returndatasize]] }
  match SolI.runWith responder (Stmt.eval 1 [] context runtime (.inlineYul assembly)) with
  | .ok (.reverted updated (.raw bytes)) =>
      match updated.state.externalInteractions with
      | [.lowLevelCall call] =>
          call.kind == .delegatecall && call.calldata == calldata && bytes == response
      | _ => false
  | _ => false

#guard checksNativeDelegatecall

private def checksRawAbiReturn (fallback : Bool) : Bool :=
  let calldata := [0x12, 0x34, 0x56, 0x78]
  let response := [0xab, 0xcd, 0xef]
  let responder := responderOfResults
    [{ kind := .delegatecall, target := 0xbeef, calldata, success := true,
       output := response }] []
  let ptr := InlineYul.Expr.read (.local "ptr")
  let assembly : InlineYul.Block :=
    { externals := []
      body :=
        [.declare "ptr" (.mload (.literal 0x40)),
         .calldataCopy ptr (.literal 0) .calldatasize,
         .declare "success" (.delegatecall .gas (.literal 0xbeef) ptr .calldatasize
           (.literal 0) (.literal 0)),
         .returndataCopy ptr (.literal 0) .returndatasize,
         .ifThen (.isZero (.read (.local "success"))) [.revert ptr .returndatasize],
         .returnBytes ptr .returndatasize] }
  let fn : FunctionDef :=
    { name := if fallback then "__fallback" else "forward"
      selector? := if fallback then none else some 0x12345678
      params := []
      returns := if fallback then [] else [{ name := "result", ty := .uint256 }]
      body := .block [.inlineYul assembly, .revertError none] }
  let contract : Contract := { functions := [fn] }
  match ABI.Contract.callCalldataAtFromWithContext 8 contract contract.context State.empty 0x42 0x99 0 calldata with
  | some tree =>
      match SolI.runWith responder tree with
      | .ok result => result.success && result.output == response
      | _ => false
  | none => false

#guard checksRawAbiReturn true
#guard checksRawAbiReturn false

#guard
  let ret : FunctionDef :=
    { name := "__fallback", selector? := none, params := [], returns := []
      body := .inlineYul { externals := [], body :=
          [.mstore8 (.literal 0) (.literal 0x7f), .returnBytes (.literal 0) (.literal 1)] } }
  let contract : Contract := { functions := [ret] }
  match ABI.Contract.callCalldataAtFromWithContext? 8 contract contract.context State.empty 0 0 0 [] with
  | some result =>
      let next : Contract := { functions := [{ ret with body := .skip }] }
      match ABI.Contract.callCalldataAtFromWithContext? 8 next next.context result.state 0 0 0 [] with
      | some ordinary => result.success && result.output == [0x7f] &&
          ordinary.success && ordinary.output.isEmpty && ordinary.state.rawReturnData?.isNone
      | none => false
  | none => false

private def checksArrayLengthWrite (size : Nat) : Bool :=
  let (runtime, leaf) := (Runtime.ofState State.empty).allocMemory (.tuple [.word 42])
  let (runtime, leaves) := runtime.allocMemory (.dynamicArray [leaf, leaf])
  let runtime := runtime.declareLocal "leaves" leaves
  let runtime := runtime.declareLocal "alias" leaves
  let runtime := runtime.declareLocal "length" (.word 0)
  let assembly : InlineYul.Block :=
    { externals := ["leaves", "alias", "length"]
      body :=
        [.mstore (.read (.external 0)) (.literal size),
         .assign (.external 2) (.mload (.read (.external 1)))] }
  let context := Context.empty
  match SolI.runFromContext 1 context (Stmt.eval 1 [] context runtime (.inlineYul assembly)) with
  | .ok (.normal updated) =>
      match updated.lookupLocal? "length", updated.derefMemoryValue leaves with
      | some (.word length), .ok (.dynamicArray values) =>
          size ≤ 2 && length == size && values.length == size &&
          values.all (fun value => match updated.derefMemoryValue value with
            | .ok (.tuple [.word 42]) => true
            | _ => false)
      | _, _ => false
  | .ok (.reverted _ .typeMismatch) => size > 2
  | _ => false

#guard checksArrayLengthWrite 0
#guard checksArrayLengthWrite 1
#guard checksArrayLengthWrite 2
#guard checksArrayLengthWrite 3

private def checksNativeLogs : Bool :=
  let context := { Context.empty with self := 0xbeef }
  let (rt, data) := (Runtime.ofState State.empty).allocMemory (.bytes [0xde, 0xad])
  let rt := rt.declareLocal "data" data
  let ptr := InlineYul.Expr.read (.external 0)
  let assembly : InlineYul.Block :=
    { externals := ["data"]
      body :=
        [.log (.binary .add ptr (.literal 32)) (.mload ptr)
           [.literal (2 ^ 256 - 1), .literal 2, .literal 3, .literal 4],
         .log (.literal (2 ^ 256 - 1)) (.literal 0) []] }
  match SolI.runFromContext 1 context (Stmt.eval 1 [] context rt (.inlineYul assembly)) with
  | .ok (.normal out) =>
      match out.state.canonicalLogEntries context.self with
      | [first, second] =>
          first.address == 0xbeef && first.topics == [2 ^ 256 - 1, 2, 3, 4] &&
          first.data == [0xde, 0xad] &&
          second.address == 0xbeef && second.topics.isEmpty && second.data.isEmpty
      | _ => false
  | _ => false

#guard checksNativeLogs

private def invalidLog : InlineYul.Block :=
  { externals := []
    body := [.log (.literal 0) (.literal 0) (List.replicate 5 (.literal 0))] }

#guard match invalidLog.check with
  | .error (.invalidTopicCount 5) => true
  | _ => false

private def cloneBindings : InlineYul.Block :=
  { externals := ["offset", "universe", "token"]
    body :=
      [.declare "ptr" (.mload (.literal 0x40)),
       .extcodecopy .address (.read (.local "ptr")) (.read (.external 0)) (.literal 51),
       .assign (.external 1) (.binary .shr (.literal 8) (.mload (.read (.local "ptr")))),
       .assign (.external 2) (.binary .shr (.literal 96)
         (.mload (.binary .add (.read (.local "ptr")) (.literal 31))))] }

#guard cloneBindings.writesCanonicalUint 1 248 &&
  !cloneBindings.writesCanonicalUint 1 247 && cloneBindings.writesCanonicalAddress 2

#guard
  let universeId := 2 ^ 248 - 1
  let token := 0x1234567890abcdefabcdef001122334455667788
  let code := List.replicate 45 0xaa ++ wordToBytesBE 31 universeId ++ wordToBytesBE 20 token
  let context := { Context.empty with self := 0xbeef, accountCodes := [(0xbeef, code)] }
  let rt := (Runtime.ofState State.empty).declareLocal "offset" (.word 45)
  let rt := (rt.declareLocal "universe" (.word 0)).declareLocal "token" (.word 0)
  match SolI.runFromContext 1 context (Stmt.eval 1 [] context rt (.inlineYul cloneBindings)) with
  | .ok (.normal out) =>
      match out.lookupLocal? "universe", out.lookupLocal? "token" with
      | some (.word u), some (.word t) => u == universeId && t == token
      | _, _ => false
  | _ => false


#guard
  let rt := Runtime.ofState State.empty
  let assembly : InlineYul.Block := { externals := [], body := [.invalid] }
  match SolI.runFromContext 1 Context.empty (Stmt.eval 1 [] Context.empty rt (.inlineYul assembly)) with
  | .ok (.reverted _ (.exceptional .invalidOpcode)) => assembly.alwaysReverts
  | _ => false

private def checksModExpBytesReclaim : Bool :=
  let encoded := wordToBytesBE 32 1 ++ wordToBytesBE 32 1 ++ wordToBytesBE 32 1 ++ [2, 5, 13]
  let (rt, result) := (Runtime.ofState State.empty).allocMemory (.bytes encoded)
  let rt := (rt.declareLocal "result" result).declareLocal "success" (.word 0)
  let context := { Context.empty with gasleft := 100000 }
  let dataPtr := InlineYul.Expr.read (.local "dataPtr")
  let assembly : InlineYul.Block :=
    { externals := ["result", "success"]
      body :=
        [.declare "dataPtr" (.binary .add (.read (.external 0)) (.literal 32)),
         .assign (.external 1) (.staticcall .gas (.literal 5) dataPtr
           (.mload (.read (.external 0))) dataPtr (.literal 1)),
         .mstore (.read (.external 0)) (.literal 1),
         .mstore (.literal 64) (.binary .add dataPtr (.literal 1))] }
  match SolI.runFromContext 4 context (Stmt.eval 1 [] context rt (.inlineYul assembly)) with
  | .ok (.normal out) =>
      let endAddress := 0xa1
      let (out, next) := out.allocMemory (.bytes [0xee])
      match out.lookupLocal? "success", out.derefMemoryValue result, out.derefMemoryValue next with
      | some (.word 1), .ok (.bytes [6]), .ok (.bytes [0xee]) =>
          out.memoryAddresses.lookup 1 == some endAddress
      | _, _, _ => false
  | _ => false

#guard checksModExpBytesReclaim

private def checksNativeSlotBinding (assignSlot : Bool) : Bool :=
  let context := Context.empty
  let layout : StorageLayout := .struct [.scalar .uint256]
  let rt := (Runtime.ofState State.empty).declareLocal "slot" (.word 0xcafe)
  let rt := rt.declareLocal "result" (.storageSlotRef 0xbeef layout)
  let assembly : InlineYul.Block :=
    { externals := ["slot", "result"], storageSlots := [1]
      body := [.ifThen (.literal (if assignSlot then 1 else 0))
        [.assign (.external 1) (.read (.external 0))]] }
  match SolI.runFromContext 1 context (Stmt.eval 1 [] context rt (.inlineYul assembly [(1, layout)])) with
  | .ok (.normal out) =>
      match out.lookupLocal? "result" with
      | some (.storageSlotRef slot shape) =>
          slot == (if assignSlot then 0xcafe else 0xbeef) && shape == layout
      | _ => false
  | _ => false

#guard checksNativeSlotBinding true
#guard checksNativeSlotBinding false

#guard
  let context := Context.empty
  let layout : StorageLayout := .struct [.scalar .uint256]
  let rt := (Runtime.ofState State.empty).declareLocal "source" (.storageSlotRef 0xcafe layout)
  let rt := rt.declareLocal "result" (.storageRef "")
  let assembly : InlineYul.Block :=
    { externals := ["source", "result"], storageSlots := [0, 1], storageSlotReads := [0]
      body := [.assign (.external 1) (.read (.external 0))] }
  match SolI.runFromContext 1 context
      (Stmt.eval 1 [] context rt (.inlineYul assembly [(0, layout), (1, layout)])) with
  | .ok (.normal out) =>
      match out.lookupLocal? "result" with
      | some (.storageSlotRef 0xcafe shape) => shape == layout
      | _ => false
  | _ => false

#guard
  let context := { Context.empty with gasleft := 100000 }
  let (rt, data) := (Runtime.ofState State.empty).allocMemory (.bytes [0x61, 0x62, 0x63])
  let rt := (rt.declareLocal "data" data).declareLocal "result" (.fixedBytes 32 0)
  let binding := InlineYul.Expr.read (.external 0)
  let payload := InlineYul.Expr.binary .add binding (.literal 32)
  let size := InlineYul.Expr.mload binding
  let assembly : InlineYul.Block :=
    { externals := ["data", "result"]
      body :=
        [.pop (.staticcall .gas (.literal 4) payload size (.literal 0) (.literal 0)),
         .assign (.external 1) (.keccak256 payload size)] }
  match SolI.runFromContext 4 context (Stmt.eval 1 [] context rt (.inlineYul assembly)) with
  | .ok (.normal out) =>
      match out.lookupLocal? "result", out.state.externalInteractions with
      | some (.fixedBytes 32 digest), [.lowLevelCall call] =>
          digest == 0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45 &&
          call.target == 4 && call.success
      | _, _ => false
  | _ => false

private def checksAbiCalldataPointer (dynamic : Bool) : Bool := Id.run do
  let pairTy : Ty := .tuple [.uint256, if dynamic then .bytesCalldata else .uint256]
  let pair : Value := .tuple [.word 42, if dynamic then .bytes [0xee] else .word 43]
  let params : List BindingDecl := [{ name := "prefix", ty := .uint256 }, { name := "pair", ty := pairTy }]
  let some data := ABI.encodeArgs? (params.map BindingDecl.ty) [.word 999, pair]
    | return false
  let assembly : InlineYul.Block :=
    { externals := ["pair", "result"], calldataPointers := [0]
      body := [.assign (.external 1) (.calldataload (.read (.external 0)))] }
  let fn : FunctionDef :=
    { name := "first", selector? := some 0x12345678, params
      paramAbiCleanups := [.none, .tuple [.none, .none]]
      returns := [{ name := "result", ty := .uint256 }]
      body := .inlineYul assembly }
  let contract : Contract := { functions := [fn] }
  let calldata := ABI.encodeSelector 0x12345678 ++ data
  match ABI.Contract.callCalldataAtFromWithContext? 8 contract contract.context State.empty 0 0 0 calldata with
  | some result => return result.success && result.output == wordToBytesBE 32 42
  | none => return false

#guard checksAbiCalldataPointer false
#guard checksAbiCalldataPointer true

#guard
  let context := Context.empty
  let fields := [Ty.uint256]
  let (rt, input) := (Runtime.ofState State.empty).allocMemory (.tuple [.word 42])
  let rt := (rt.declareLocal "input" input).declareLocal "result" (.tuple [.word 0])
  let rt := (rt.declareLocal "pointer" (.word 0)).declareLocal "readback" (.word 0)
  let ptr := InlineYul.Expr.read (.local "ptr")
  let copy : InlineYul.Block :=
    { externals := ["input", "result", "pointer"], memoryStructs := [0, 1]
      body :=
        [.declare "ptr" (.mload (.literal 64)),
         .mcopy ptr (.read (.external 0)) (.literal 32),
         .assign (.external 1) ptr,
         .assign (.external 2) ptr,
         .mstore (.literal 64) (.binary .add ptr (.literal 32))] }
  let readback : InlineYul.Block :=
    { externals := ["pointer", "readback"]
      body := [.assign (.external 1) (.mload (.read (.external 0)))] }
  let body := Stmt.block
    [.inlineYul copy [] [(0, fields), (1, fields)],
     .assign (.index (.var "result") (.word 0)) (.word 43),
     .inlineYul readback]
  match SolI.runFromContext 1 context (Stmt.eval 4 [] context rt body) with
  | .ok (.normal out) =>
      match out.lookupLocal? "readback", out.derefMemoryValue input with
      | some (.word 43), .ok (.tuple [.word 42]) => true
      | _, _ => false
  | _ => false

#guard
  let fields := [Ty.address, .bool, .bytesCalldata]
  let calls := Ty.dynamicArray (.tuple fields)
  let allow := Value.tuple [.word 0xfeed, .word 1, .bytes []]
  let reject := Value.tuple [.word 0xfeed, .word 0, .bytes []]
  let assembly : InlineYul.Block :=
    { externals := ["calli", "flag"], calldataPointers := [0]
      body := [.assign (.external 1) (.calldataload
        (.binary .add (.read (.external 0)) (.literal 32)))] }
  let fn : FunctionDef :=
    { name := "secondFlag", selector? := some 0x12345678
      params := [{ name := "calls", ty := calls }]
      paramAbiCleanups := [.dynamicArray (.tuple [.none, .none, .none])]
      returns := [{ name := "flag", ty := .uint256 }]
      body := .block [.varDecl (.tuple fields) "calli" (some (.index (.var "calls") (.word 1))),
        .inlineYul assembly] }
  let contract : Contract := { functions := [fn] }
  match ABI.encodeArgs? [calls] [.dynamicArray [allow, reject]] with
  | none => false
  | some args =>
      match ABI.Contract.callCalldataAtFromWithContext? 12 contract contract.context State.empty
          0 0 0 (ABI.encodeSelector 0x12345678 ++ args) with
      | some result => result.success && result.output == wordToBytesBE 32 0
      | none => false
