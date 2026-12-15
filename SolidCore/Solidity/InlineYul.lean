import SolidCore.Solidity.Shared.Precompile
import SolidCore.Solidity.Keccak

/-! Straight-line inline Yul word operations. The enclosing Solidity
interpreter supplies the external word bindings. Yul declarations remain
local to the assembly block. Word loads and stores share the Solidity
scratch area and unused memory beyond the free-memory pointer. -/
namespace SolidCore.Solidity.InlineYul

open Shared

inductive Ref where
  | local (name : String)
  | external (index : Nat)
  deriving Repr

inductive BinaryOp where
  | add | sub | mul | div | mod | eq | lt | gt | or | and | shl | shr | byte
  deriving Repr

def BinaryOp.eval : BinaryOp → Word → Word → Word
  | .add => addWord
  | .sub => subWord
  | .mul => mulWord
  | .div => divWord
  | .mod => modWord
  | .eq => eqWord
  | .lt => ltWord
  | .gt => gtWord
  | .or => orWord
  | .and => andWord
  | .shl => shlWord
  | .shr => shrWord
  | .byte => byteWord

inductive Expr where
  | literal (value : Word)
  | read (ref : Ref)
  | bitNot (value : Expr)
  | isZero (value : Expr)
  | binary (op : BinaryOp) (left right : Expr)
  | mulmod (left right modulus : Expr)
  | mload (offset : Expr)
  | keccak256 (offset size : Expr)
  | gas
  | address
  | calldatasize
  | calldataload (offset : Expr)
  | staticcall (gas target inputOffset inputSize outputOffset outputSize : Expr)
  | delegatecall (gas target inputOffset inputSize outputOffset outputSize : Expr)
  | call (gas target value inputOffset inputSize outputOffset outputSize : Expr)
  | returndatasize
  | create (value offset size : Expr)
  | create2 (value offset size salt : Expr)
  deriving Repr

inductive Stmt where
  | declare (name : String) (value : Expr)
  | assign (target : Ref) (value : Expr)
  | pop (value : Expr)
  | mstore (offset value : Expr)
  | mstore8 (offset value : Expr)
  | mcopy (target offset size : Expr)
  | calldataCopy (target offset size : Expr)
  | extcodecopy (account target offset size : Expr)
  | log (offset size : Expr) (topics : List Expr)
  | returnBytes (offset size : Expr)
  | revert (offset size : Expr)
  | invalid
  | returndataCopy (target offset size : Expr)
  | ifThen (condition : Expr) (body : List Stmt)
  deriving Repr

structure Block where
  externals : List String
  storageSlots : List Nat := []
  storageSlotReads : List Nat := []
  calldataPointers : List Nat := []
  memoryStructs : List Nat := []
  body : List Stmt
  deriving Repr

abbrev Bindings := List (String × Word)

inductive Error where
  | unknownLocal (name : String)
  | unknownExternal (index : Nat)
  | duplicateLocal (name : String)
  | memoryBounds (offset size : Nat)
  | unavailableHost
  | returndataBounds
  | invalidOpcode
  | storageSlotRead (index : Nat)
  | invalidTopicCount (count : Nat)
  | exhaustedTraversal
  deriving Repr

def scratchSize : Nat := 64

structure Memory where
  scratch : List Nat := []
  freePointer : Word := 0x80
  reservedWords? : Option (List Nat) := none
  temporary : List (Nat × Nat) := []
  retainedStructs : List (Nat × Nat) := []
  /-- Encoded Solidity allocations exposed by external bytes bindings. -/
  allocated : List (Nat × List Nat) := []
  deriving Repr

private def paddedPrefix (size : Nat) (bytes : List Nat) : List Nat :=
  bytes.take size ++ List.replicate (size - bytes.length) 0

private def Memory.readAllocated? (memory : Memory) (offset size : Nat) :
    Option (List Nat) :=
  memory.allocated.findSome? fun (base, bytes) =>
    if base ≤ offset && offset + size ≤ base + bytes.length then
      some ((bytes.drop (offset - base)).take size)
    else none

private def Memory.temporaryStart (memory : Memory) : Nat :=
  memory.temporary.foldl (fun low (address, _) => min low address) memory.freePointer

private def Memory.overlapsAllocation (memory : Memory) (offset size : Nat) : Bool :=
  memory.allocated.any fun (base, bytes) =>
    offset < base + bytes.length && base < offset + size

private def Memory.reservedWords (memory : Memory) : List Nat :=
  memory.reservedWords?.getD (Precompile.wordBytesBE memory.freePointer ++ List.replicate 32 0)

private def Memory.reservedBytes (memory : Memory) : List Nat :=
  paddedPrefix scratchSize memory.scratch ++ memory.reservedWords

private def Memory.restoreSolidityMemory (memory : Memory) : Except Error Memory := do
  let reserved := memory.reservedWords
  let pointer := Precompile.bytesToWordBE (reserved.take 32)
  if pointer < 0x80 || pointer > 2 ^ 25 || (reserved.drop 32).any (· != 0) then
    throw (.memoryBounds 0x40 64)
  pure { memory with freePointer := pointer, reservedWords? := none }

def Memory.readBytes (memory : Memory) (offset size : Nat) : Except Error (List Nat) :=
  if size == 0 then pure []
  else if offset < 0x80 && offset + size ≤ 2 ^ 25 then
    let reserved := (memory.reservedBytes.drop offset).take size
    let remaining := size - reserved.length
    let tail := (List.range remaining).map fun i =>
      let address := 0x80 + i
      match memory.readAllocated? address 1 with
      | some [byte] => byte
      | _ => (memory.temporary.lookup address).getD 0
    pure (reserved ++ tail)
  else
    match memory.readAllocated? offset size with
    | some bytes => pure bytes
    | none =>
        if max 0x80 memory.temporaryStart ≤ offset && !memory.overlapsAllocation offset size then
          pure ((List.range size).map fun i => (memory.temporary.lookup (offset + i)).getD 0)
        else throw (.memoryBounds offset size)

def Memory.readWord (memory : Memory) (offset : Nat) : Except Error Word :=
  Precompile.bytesToWordBE <$> memory.readBytes offset 32

private def inAllocation (offset size : Nat) (region : Nat × List Nat) : Bool :=
  region.1 ≤ offset && offset + size ≤ region.1 + region.2.length

private def Memory.writable (memory : Memory) (offset size : Nat) : Bool :=
  size == 0 || offset + size ≤ 0x80 ||
    max 0x80 memory.temporaryStart ≤ offset ||
    memory.allocated.any (inAllocation offset size) ||
    memory.retainedStructs.any (fun (base, length) => base ≤ offset && offset + size ≤ base + length)

/-- Bound bulk copies before allocating their zero padding. -/
private def Memory.copyWritable (memory : Memory) (offset size : Nat) : Bool :=
  size == 0 || (offset + size ≤ 2 ^ 25 && memory.writable offset size)

def Memory.writeBytes (memory : Memory) (offset : Nat) (bytes : List Nat) : Except Error Memory :=
  let finish := offset + bytes.length
  if !memory.writable offset bytes.length then throw (.memoryBounds offset bytes.length)
  else if bytes.isEmpty then pure memory
  else if finish ≤ scratchSize then
    pure { memory with scratch := paddedPrefix offset memory.scratch ++
      bytes ++ memory.scratch.drop finish }
  else if finish ≤ 0x80 then
    let before := memory.reservedBytes
    let image := before.take offset ++ bytes ++ before.drop finish
    let reserved := image.drop scratchSize
    let pointer := Precompile.bytesToWordBE (reserved.take 32)
    pure { memory with
      scratch := image.take scratchSize
      reservedWords? := some reserved
      freePointer := if 0x80 ≤ pointer && pointer ≤ 2 ^ 25 then pointer else memory.freePointer }
  else if !memory.allocated.any (inAllocation offset bytes.length) then
    let written := bytes.zipIdx.map fun (byte, i) => (offset + i, byte)
    let previous := memory.temporary.filter fun (address, _) =>
      address < offset || finish ≤ address
    pure { memory with temporary := written ++ previous }
  else
    let allocated := memory.allocated.map fun region =>
      if (inAllocation offset bytes.length region) then
        let start := offset - region.1
        (region.1, region.2.take start ++ bytes ++ region.2.drop (start + bytes.length))
      else region
    pure { memory with allocated }

def Memory.writeWord (memory : Memory) (offset : Nat) (word : Word) : Except Error Memory :=
  memory.writeBytes offset (Precompile.wordBytesBE word)

private structure Frame where
  locals : Bindings := []
  externals : Array Word
  memory : Memory
  returndata : List Nat

private def Frame.read (frame : Frame) : Ref → Except Error Word
  | .local name =>
      match frame.locals.lookup name with
      | some value => .ok value
      | none => .error (.unknownLocal name)
  | .external index =>
      match frame.externals[index]? with
      | some value => .ok value
      | none => .error (.unknownExternal index)

private def Frame.assign (frame : Frame) (target : Ref) (value : Word) :
    Except Error Frame := do
  let _ ← frame.read target
  match target with
  | .local name =>
      pure { frame with locals := (name, value) :: frame.locals }
  | .external index =>
      pure { frame with externals := frame.externals.set! index value }

inductive CallKind where
  | staticcall
  | delegatecall
  | call (value : Word)
  deriving BEq

structure CallRequest where
  gas : Word
  target : Word
  input : List Nat
  kind : CallKind

structure CallResponse where
  success : Bool
  output : List Nat

structure CreateRequest where
  value : Word
  initCode : List Nat
  salt? : Option Word

structure CreateResponse where
  address : Word
  returndata : List Nat

structure Host (m : Type → Type) where
  gas : m Word
  address : Word := 0
  calldata : List Nat := []
  call : CallRequest → m CallResponse
  code : Word → m (List Nat)
  create : CreateRequest → m CreateResponse
  log : List Word → List Nat → m Unit

private abbrev EvalM (m : Type → Type) := StateT Frame (ExceptT Error m)

private def fromExcept [Monad m] (result : Except Error α) : EvalM m α :=
  match result with
  | .ok value => pure value
  | .error err => throw err

private def hostAction [Monad m] (action : m α) : EvalM m α :=
  fun frame => ExceptT.mk do
    let value ← action
    pure (.ok (value, frame))

/-- The modeled buffers consist of reserved memory and the initialized
temporary extent. Gaps within either extent are zero-filled. -/
private def Memory.bufferAvailable (memory : Memory) (offset size : Word) : Bool :=
  let finish := memory.temporary.foldl (fun hi (address, _) => max hi (address + 1)) 0
  size == 0 || (offset < 0x80 && offset + size ≤ 2 ^ 25) ||
    (max 0x80 memory.temporaryStart ≤ offset &&
      offset + size ≤ finish && size ≤ memory.temporary.length) ||
    memory.allocated.any (inAllocation offset size)

private def Memory.bufferSlice (memory : Memory) (offset size : Word) :
    Except Error (List Nat) :=
  if memory.bufferAvailable offset size then memory.readBytes offset size
  else throw (.memoryBounds offset size)

private def evalCall [Monad m] (host : Host m) (gas target : Word)
    (kind : CallKind) (inOffset inSize outOffset outSize : Word) : EvalM m Word := do
  let frame ← get
  let input ← fromExcept (frame.memory.bufferSlice inOffset inSize)
  if !frame.memory.writable outOffset outSize then
    throw (.memoryBounds outOffset outSize)
  let response ← hostAction (host.call { gas, target, input, kind })
  let memory ← fromExcept (frame.memory.writeBytes outOffset (response.output.take outSize))
  set { frame with memory, returndata := response.output }
  pure (if response.success then 1 else 0)

private def evalCreate [Monad m] (host : Host m) (value offset size : Word)
    (salt? : Option Word) : EvalM m Word := do
  let frame ← get
  let initCode ← fromExcept (frame.memory.bufferSlice offset size)
  let response ← hostAction (host.create { value, initCode, salt? })
  set { frame with returndata := response.returndata }
  pure response.address

private def Expr.eval [Monad m] (host : Host m) : Expr → EvalM m Word
  | .literal value => pure (norm value)
  | .read ref => do
      fromExcept ((← get).read ref)
  | .bitNot value => return notWord (← value.eval host)
  | .isZero value => return iszeroWord (← value.eval host)
  | .binary op left right => do
      let r ← right.eval host
      let l ← left.eval host
      pure (op.eval l r)
  | .mulmod left right modulus => do
      let modValue ← modulus.eval host
      let r ← right.eval host
      let l ← left.eval host
      pure (mulmodWord l r modValue)
  | .mload offset => do
      let offset ← offset.eval host
      fromExcept ((← get).memory.readWord offset)
  | .keccak256 offset size => do
      let size ← size.eval host
      let offset ← offset.eval host
      let bytes ← fromExcept ((← get).memory.bufferSlice offset size)
      pure (Precompile.bytesToWordBE (Source.Keccak.keccak256Bytes bytes))
  | .gas => hostAction host.gas
  | .address => pure (host.address % 2 ^ 160)
  | .calldatasize => pure host.calldata.length
  | .calldataload offset => do
      let offset ← offset.eval host
      let bytes := (host.calldata.drop offset).take 32
      pure (Precompile.bytesToWordBE (bytes ++ List.replicate (32 - bytes.length) 0))
  | expr@(.staticcall gasExpr target inOffset inSize outOffset outSize)
  | expr@(.delegatecall gasExpr target inOffset inSize outOffset outSize) => do
      let outSize ← outSize.eval host
      let outOffset ← outOffset.eval host
      let inSize ← inSize.eval host
      let inOffset ← inOffset.eval host
      let target ← target.eval host
      let gas ← gasExpr.eval host
      let kind := match expr with | .delegatecall .. => .delegatecall | _ => .staticcall
      evalCall host gas target kind inOffset inSize outOffset outSize
  | .call gasExpr target value inOffset inSize outOffset outSize => do
      let outSize ← outSize.eval host
      let outOffset ← outOffset.eval host
      let inSize ← inSize.eval host
      let inOffset ← inOffset.eval host
      let value ← value.eval host
      let target ← target.eval host
      let gas ← gasExpr.eval host
      evalCall host gas target (.call value) inOffset inSize outOffset outSize
  | .returndatasize => return (← get).returndata.length
  | .create value offset size => do
      let size ← size.eval host
      let offset ← offset.eval host
      let value ← value.eval host
      evalCreate host value offset size none
  | .create2 value offset size salt => do
      let salt ← salt.eval host
      let size ← size.eval host
      let offset ← offset.eval host
      let value ← value.eval host
      evalCreate host value offset size (some salt)

private def Ref.check (externals : Nat) (locals : List String) : Ref → Except Error Unit
  | .local name =>
      if locals.contains name then pure () else throw (.unknownLocal name)
  | .external index =>
      if index < externals then pure () else throw (.unknownExternal index)

private def Expr.check (externals : Nat) (storageSlots : List Nat) (locals : List String) : Expr → Except Error Unit
  | .literal _ | .gas | .address | .calldatasize | .returndatasize => pure ()
  | .read ref => do
      if let .external index := ref then
        if storageSlots.contains index then throw (.storageSlotRead index)
      ref.check externals locals
  | .bitNot value | .isZero value | .mload value | .calldataload value => value.check externals storageSlots locals
  | .binary _ left right => do
      left.check externals storageSlots locals
      right.check externals storageSlots locals
  | .keccak256 offset size => do
      offset.check externals storageSlots locals
      size.check externals storageSlots locals
  | .mulmod left right modulus => do
      left.check externals storageSlots locals
      right.check externals storageSlots locals
      modulus.check externals storageSlots locals
  | .staticcall gasExpr target inOffset inSize outOffset outSize
  | .delegatecall gasExpr target inOffset inSize outOffset outSize => do
      gasExpr.check externals storageSlots locals
      target.check externals storageSlots locals
      inOffset.check externals storageSlots locals
      inSize.check externals storageSlots locals
      outOffset.check externals storageSlots locals
      outSize.check externals storageSlots locals
  | .call gasExpr target value inOffset inSize outOffset outSize => do
      gasExpr.check externals storageSlots locals
      target.check externals storageSlots locals
      value.check externals storageSlots locals
      inOffset.check externals storageSlots locals
      inSize.check externals storageSlots locals
      outOffset.check externals storageSlots locals
      outSize.check externals storageSlots locals
  | .create value offset size => do
      value.check externals storageSlots locals
      offset.check externals storageSlots locals
      size.check externals storageSlots locals
  | .create2 value offset size salt => do
      value.check externals storageSlots locals
      offset.check externals storageSlots locals
      size.check externals storageSlots locals
      salt.check externals storageSlots locals

mutual

private def Stmt.nodeCount : Stmt → Nat
  | .ifThen _ body => 1 + stmtCount body
  | _ => 1
termination_by stmt => sizeOf stmt

private def stmtCount : List Stmt → Nat
  | [] => 0
  | stmt :: rest => stmt.nodeCount + stmtCount rest
termination_by stmts => sizeOf stmts

end

private def checkStmts (externals : Nat) (storageSlots : List Nat) :
    Nat → List String → List Stmt → Except Error Unit
  | _, _, [] => pure ()
  | 0, _, _ => throw .exhaustedTraversal
  | fuel + 1, locals, stmt :: rest => do
      match stmt with
      | .declare name value =>
          if locals.contains name then throw (.duplicateLocal name)
          value.check externals storageSlots locals
          checkStmts externals storageSlots fuel (name :: locals) rest
      | .assign target value =>
          value.check externals storageSlots locals
          target.check externals locals
          checkStmts externals storageSlots fuel locals rest
      | .pop value =>
          value.check externals storageSlots locals
          checkStmts externals storageSlots fuel locals rest
      | .mstore offset value | .mstore8 offset value | .returnBytes offset value | .revert offset value =>
          offset.check externals storageSlots locals
          value.check externals storageSlots locals
          checkStmts externals storageSlots fuel locals rest
      | .returndataCopy target offset size | .mcopy target offset size
      | .calldataCopy target offset size =>
          target.check externals storageSlots locals
          offset.check externals storageSlots locals
          size.check externals storageSlots locals
          checkStmts externals storageSlots fuel locals rest
      | .extcodecopy account target offset size =>
          account.check externals storageSlots locals
          target.check externals storageSlots locals
          offset.check externals storageSlots locals
          size.check externals storageSlots locals
          checkStmts externals storageSlots fuel locals rest
      | .log offset size topics => do
          if topics.length > 4 then throw (.invalidTopicCount topics.length)
          offset.check externals storageSlots locals
          size.check externals storageSlots locals
          for topic in topics do
            topic.check externals storageSlots locals
          checkStmts externals storageSlots fuel locals rest
      | .invalid => checkStmts externals storageSlots fuel locals rest
      | .ifThen condition body =>
          condition.check externals storageSlots locals
          checkStmts externals storageSlots fuel locals body
          checkStmts externals storageSlots fuel locals rest

def Block.check (assembly : Block) : Except Error Unit :=
  let writeOnly := assembly.storageSlots.filter (fun index => !assembly.storageSlotReads.contains index)
  checkStmts assembly.externals.length writeOnly (stmtCount assembly.body) [] assembly.body

def Block.readStorageSlotNames (assembly : Block) : List String :=
  assembly.storageSlotReads.filterMap (fun index => assembly.externals[index]?)

def Block.definitelyAssignedSlots (assembly : Block) : List String :=
  assembly.body.filterMap fun
    | .assign (.external index) _ =>
        if assembly.storageSlots.contains index then assembly.externals[index]? else none
    | _ => none

private def allStmts : Nat → List Stmt → List Stmt
  | 0, _ | _, [] => []
  | fuel + 1, stmt :: rest =>
      match stmt with
      | .ifThen _ body => stmt :: (allStmts fuel body ++ allStmts fuel rest)
      | _ => stmt :: allStmts fuel rest

def Block.writesExternal (assembly : Block) (index : Nat) : Bool :=
  (allStmts (stmtCount assembly.body) assembly.body).any fun
    | .assign (.external target) _ => target == index
    | _ => false

private def Expr.canonicalBool : Expr → Bool
  | .literal value => value == 0 || value == 1
  | .isZero _ | .binary .eq _ _ | .binary .lt _ _ | .binary .gt _ _ | .staticcall .. | .call .. => true
  | .binary .or left right | .binary .and left right => left.canonicalBool && right.canonicalBool
  | _ => false

private def Block.writesOnly (assembly : Block) (index : Nat) (allowed : Expr → Bool) : Bool :=
  (allStmts (stmtCount assembly.body) assembly.body).all fun
    | .assign (.external target) value => target != index || allowed value
    | _ => true

def Block.writesCanonicalBool (assembly : Block) (index : Nat) : Bool :=
  assembly.writesOnly index Expr.canonicalBool

private def Expr.fitsUnsigned (bits : Nat) : Expr → Bool
  | .literal value => value < 2 ^ bits
  | .binary .shr (.literal shift) _ => 256 ≤ min (norm shift) 256 + bits
  | .binary .and (.literal mask) _ | .binary .and _ (.literal mask) => mask < 2 ^ bits
  | .address | .create .. | .create2 .. => 160 ≤ bits
  | _ => false

def Block.writesCanonicalUint (assembly : Block) (index bits : Nat) : Bool :=
  assembly.writesOnly index (Expr.fitsUnsigned bits)

def Block.writesCanonicalAddress (assembly : Block) (index : Nat) : Bool :=
  assembly.writesCanonicalUint index 160

private def Expr.hostEffect : Expr → Nat
  | .call .. | .delegatecall .. | .create .. | .create2 .. => 2
  | .gas | .address | .staticcall .. => 1
  | .bitNot value | .isZero value | .mload value | .calldataload value => value.hostEffect
  | .binary _ left right | .keccak256 left right => max left.hostEffect right.hostEffect
  | .mulmod left right modulus => max left.hostEffect (max right.hostEffect modulus.hostEffect)
  | .literal _ | .read _ | .calldatasize | .returndatasize => 0

def Block.hostEffect (assembly : Block) : Nat :=
  (allStmts (stmtCount assembly.body) assembly.body).foldl (fun effect stmt =>
    max effect (match stmt with
      | .declare _ value | .assign _ value | .ifThen value _ | .pop value => value.hostEffect
      | .mstore offset value | .mstore8 offset value | .returnBytes offset value | .revert offset value =>
          max offset.hostEffect value.hostEffect
      | .returndataCopy target offset size | .mcopy target offset size
      | .calldataCopy target offset size =>
          max target.hostEffect (max offset.hostEffect size.hostEffect)
      | .log .. => 2
      | .invalid => 0
      | .extcodecopy account target offset size =>
          max 1 (max account.hostEffect (max target.hostEffect (max offset.hostEffect size.hostEffect))))) 0

def Block.returnsBytes (assembly : Block) : Bool :=
  (allStmts (stmtCount assembly.body) assembly.body).any fun
    | .returnBytes .. => true
    | _ => false

def Block.alwaysReverts (assembly : Block) : Bool :=
  !assembly.returnsBytes && assembly.body.any fun
    | .revert .. | .invalid => true
    | _ => false

inductive Result where
  | normal (externals : Array Word) (memory : Memory)
  | reverted (bytes : List Nat)
  | returned (bytes : List Nat)
  deriving Repr

private inductive Halt where
  | revert (bytes : List Nat)
  | returnBytes (bytes : List Nat)

private def evalStmts [Monad m] (host : Host m) :
    Nat → List Stmt → EvalM m (Option Halt)
  | _, [] => pure none
  | 0, _ => throw .exhaustedTraversal
  | fuel + 1, stmt :: rest => do
      match stmt with
      | .declare name value =>
          if ((← get).locals.lookup name).isSome then
            throw (.duplicateLocal name)
          let word ← value.eval host
          modify fun frame => { frame with locals := (name, word) :: frame.locals }
      | .assign target value =>
          let word ← value.eval host
          set (← fromExcept ((← get).assign target word))
      | .pop value =>
          let _ ← value.eval host
      | .mstore offset value =>
          let word ← value.eval host
          let offset ← offset.eval host
          let frame ← get
          let memory ← fromExcept (frame.memory.writeWord offset word)
          set { frame with memory }
      | .mstore8 offset value =>
          let byte ← value.eval host
          let offset ← offset.eval host
          let frame ← get
          let memory ← fromExcept (frame.memory.writeBytes offset [byte % 256])
          set { frame with memory }
      | .mcopy target offset size =>
          let size ← size.eval host
          let offset ← offset.eval host
          let target ← target.eval host
          let frame ← get
          let bytes ← fromExcept (frame.memory.bufferSlice offset size)
          let memory ← fromExcept (frame.memory.writeBytes target bytes)
          set { frame with memory }
      | .calldataCopy target offset size =>
          let size ← size.eval host
          let offset ← offset.eval host
          let target ← target.eval host
          let frame ← get
          -- Reject impractically large EVM memory expansion before materializing the bytes.
          if !frame.memory.copyWritable target size then
            throw (.memoryBounds target size)
          let memory ← fromExcept (frame.memory.writeBytes target
            (paddedPrefix size (host.calldata.drop offset)))
          set { frame with memory }
      | .extcodecopy account target offset size =>
          let size ← size.eval host
          let offset ← offset.eval host
          let target ← target.eval host
          let account ← account.eval host
          let frame ← get
          if !frame.memory.copyWritable target size then
            throw (.memoryBounds target size)
          let code ← hostAction (host.code account)
          let memory ← fromExcept (frame.memory.writeBytes target
            (paddedPrefix size (code.drop offset)))
          set { frame with memory }
      | .revert offset size =>
          let size ← size.eval host
          let offset ← offset.eval host
          return some (.revert (← fromExcept ((← get).memory.bufferSlice offset size)))
      | .invalid => throw .invalidOpcode
      | .returnBytes offset size =>
          let size ← size.eval host
          let offset ← offset.eval host
          return some (.returnBytes (← fromExcept ((← get).memory.bufferSlice offset size)))
      | .returndataCopy target offset size =>
          let size ← size.eval host
          let offset ← offset.eval host
          let target ← target.eval host
          let frame ← get
          if offset + size > frame.returndata.length then throw .returndataBounds
          let memory ← fromExcept (frame.memory.writeBytes target
            ((frame.returndata.drop offset).take size))
          set { frame with memory }
      | .log offset size topics =>
          if topics.length > 4 then throw (.invalidTopicCount topics.length)
          let topics ← topics.reverse.mapM (Expr.eval host)
          let size ← size.eval host
          let offset ← offset.eval host
          let bytes ← fromExcept ((← get).memory.bufferSlice offset size)
          hostAction (host.log topics.reverse bytes)
      | .ifThen condition body =>
          let condition ← condition.eval host
          if condition != 0 then
            let outer := (← get).locals.map Prod.fst
            if let some bytes ← evalStmts host fuel body then
              return some bytes
            modify fun frame => { frame with locals := frame.locals.filter (fun (name, _) => outer.contains name) }
      evalStmts host fuel rest

def runWith [Monad m] (host : Host m) (stmts : List Stmt) (externals : Array Word)
    (memory : Memory := {}) (returndata : List Nat := []) : m (Except Error Result) := do
  let result ← ((evalStmts host (stmtCount stmts) stmts).run { externals, memory, returndata }).run
  pure (result.bind fun (reverted, frame) =>
    match reverted with
    | some (.revert bytes) => pure (.reverted bytes)
    | some (.returnBytes bytes) => pure (.returned bytes)
    | none => .normal frame.externals <$> frame.memory.restoreSolidityMemory)

/-- Run a block without an external execution environment. -/
def run (stmts : List Stmt) (externals : Array Word) (memory : Memory := {}) :
    Except Error Result := do
  runWith (m := Except Error)
    { gas := .error .unavailableHost
      call := fun _ => .error .unavailableHost
      code := fun _ => .error .unavailableHost
      create := fun _ => .error .unavailableHost
      log := fun _ _ => .error .unavailableHost }
    stmts externals memory >>= id

end SolidCore.Solidity.InlineYul
