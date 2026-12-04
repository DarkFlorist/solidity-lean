import SolidCore.Solidity.Shared.Precompile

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
  | add | sub | mul | div | mod | eq | lt | gt | or | shr | byte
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
  deriving Repr

inductive Stmt where
  | declare (name : String) (value : Expr)
  | assign (target : Ref) (value : Expr)
  | mstore (offset value : Expr)
  | revert (offset size : Expr)
  deriving Repr

structure Block where
  externals : List String
  body : List Stmt
  deriving Repr

abbrev Bindings := List (String × Word)

inductive Error where
  | unknownLocal (name : String)
  | unknownExternal (index : Nat)
  | duplicateLocal (name : String)
  | memoryBounds (offset size : Nat)
  deriving Repr

def scratchSize : Nat := 64

structure Memory where
  scratch : List Nat := []
  freePointer : Word := 0x80
  temporary : List (Nat × Nat) := []
  deriving Repr

private def paddedPrefix (size : Nat) (bytes : List Nat) : List Nat :=
  bytes.take size ++ List.replicate (size - bytes.length) 0

def Memory.readBytes (memory : Memory) (offset size : Nat) : Except Error (List Nat) :=
  if size == 0 then pure []
  else if offset + size ≤ 0x80 then
    let reserved := paddedPrefix scratchSize memory.scratch ++
      Precompile.wordBytesBE memory.freePointer ++ List.replicate 32 0
    pure ((reserved.drop offset).take size)
  else if max 0x80 memory.freePointer ≤ offset then
    pure ((List.range size).map fun i => (memory.temporary.lookup (offset + i)).getD 0)
  else
    throw (.memoryBounds offset size)

def Memory.readWord (memory : Memory) (offset : Nat) : Except Error Word :=
  Precompile.bytesToWordBE <$> memory.readBytes offset 32

def Memory.writeBytes (memory : Memory) (offset : Nat) (bytes : List Nat) : Except Error Memory :=
  let finish := offset + bytes.length
  if bytes.isEmpty then pure memory
  else if finish ≤ scratchSize then
    pure { memory with scratch := paddedPrefix offset memory.scratch ++
      bytes ++ memory.scratch.drop finish }
  else if max 0x80 memory.freePointer ≤ offset then
    let written := bytes.zipIdx.map fun (byte, i) => (offset + i, byte)
    let previous := memory.temporary.filter fun (address, _) =>
      address < offset || finish ≤ address
    pure { memory with temporary := written ++ previous }
  else
    throw (.memoryBounds offset bytes.length)

def Memory.writeWord (memory : Memory) (offset : Nat) (word : Word) : Except Error Memory :=
  memory.writeBytes offset (Precompile.wordBytesBE word)

private structure Frame where
  locals : Bindings := []
  externals : Array Word
  memory : Memory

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

private def Expr.eval (frame : Frame) : Expr → Except Error Word
  | .literal value => pure (norm value)
  | .read ref => frame.read ref
  | .bitNot value => return notWord (← value.eval frame)
  | .isZero value => return iszeroWord (← value.eval frame)
  | .binary op left right => do
      let r ← right.eval frame
      let l ← left.eval frame
      pure (op.eval l r)
  | .mulmod left right modulus => do
      let m ← modulus.eval frame
      let r ← right.eval frame
      let l ← left.eval frame
      pure (mulmodWord l r m)
  | .mload offset => do
      frame.memory.readWord (← offset.eval frame)

private def Ref.check (externals : Nat) (locals : List String) : Ref → Except Error Unit
  | .local name =>
      if locals.contains name then pure () else throw (.unknownLocal name)
  | .external index =>
      if index < externals then pure () else throw (.unknownExternal index)

private def Expr.check (externals : Nat) (locals : List String) : Expr → Except Error Unit
  | .literal _ => pure ()
  | .read ref => ref.check externals locals
  | .bitNot value | .isZero value | .mload value => value.check externals locals
  | .binary _ left right => do
      left.check externals locals
      right.check externals locals
  | .mulmod left right modulus => do
      left.check externals locals
      right.check externals locals
      modulus.check externals locals

private def checkStmts (externals : Nat) (locals : List String) : List Stmt → Except Error Unit
  | [] => pure ()
  | .declare name value :: rest => do
      if locals.contains name then throw (.duplicateLocal name)
      value.check externals locals
      checkStmts externals (name :: locals) rest
  | .assign target value :: rest => do
      value.check externals locals
      target.check externals locals
      checkStmts externals locals rest
  | .mstore offset value :: rest | .revert offset value :: rest => do
      offset.check externals locals
      value.check externals locals
      checkStmts externals locals rest

def Block.check (assembly : Block) : Except Error Unit :=
  checkStmts assembly.externals.length [] assembly.body

def Block.writesExternal (assembly : Block) (index : Nat) : Bool :=
  assembly.body.any fun
    | .assign (.external target) _ => target == index
    | _ => false

def Block.alwaysReverts (assembly : Block) : Bool :=
  assembly.body.any fun
    | .revert .. => true
    | _ => false

inductive Result where
  | normal (externals : Array Word) (memory : Memory)
  | reverted (bytes : List Nat)
  deriving Repr

private def evalStmts (frame : Frame) : List Stmt → Except Error Result
  | [] => pure (.normal frame.externals frame.memory)
  | .declare name value :: rest => do
      if (frame.locals.lookup name).isSome then
        throw (.duplicateLocal name)
      let word ← value.eval frame
      evalStmts { frame with locals := (name, word) :: frame.locals } rest
  | .assign target value :: rest => do
      let word ← value.eval frame
      evalStmts (← frame.assign target word) rest
  | .mstore offset value :: rest => do
      let word ← value.eval frame
      let offset ← offset.eval frame
      let memory ← frame.memory.writeWord offset word
      evalStmts { frame with memory } rest
  | .revert offset size :: _ => do
      let size ← size.eval frame
      let offset ← offset.eval frame
      if size == 0 then pure (.reverted [])
      else if offset + size > scratchSize then throw (.memoryBounds offset size)
      else pure (.reverted (paddedPrefix size (frame.memory.scratch.drop offset)))

/-- Run a block with its own local scope and the Solidity frame's memory. -/
def run (stmts : List Stmt) (externals : Array Word) (memory : Memory := {}) :
    Except Error Result :=
  evalStmts { externals, memory } stmts

end SolidCore.Solidity.InlineYul
