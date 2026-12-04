import SolidCore.Solidity.Shared.Precompile

/-! Straight-line inline Yul word operations. The enclosing Solidity
interpreter supplies the external word bindings. Yul declarations remain
local to the assembly block. The block can access the Solidity frame’s
64-byte scratch area. -/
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
  deriving Repr

inductive Stmt where
  | declare (name : String) (value : Expr)
  | assign (target : Ref) (value : Expr)
  | mstore (offset : Nat) (value : Expr)
  | revert (offset size : Nat)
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
  | scratchBounds (offset size : Nat)
  deriving Repr

private structure Frame where
  locals : Bindings := []
  externals : Array Word
  scratch : List Nat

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

def scratchSize : Nat := 64

private def paddedPrefix (size : Nat) (bytes : List Nat) : List Nat :=
  bytes.take size ++ List.replicate (size - bytes.length) 0

def Block.writesExternal (assembly : Block) (index : Nat) : Bool :=
  assembly.body.any fun
    | .assign (.external target) _ => target == index
    | _ => false

def Block.alwaysReverts (assembly : Block) : Bool :=
  assembly.body.any fun
    | .revert .. => true
    | _ => false

inductive Result where
  | normal (externals : Array Word) (scratch : List Nat)
  | reverted (bytes : List Nat)
  deriving Repr

private def evalStmts (frame : Frame) : List Stmt → Except Error Result
  | [] => pure (.normal frame.externals frame.scratch)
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
      if offset + 32 > scratchSize then
        throw (.scratchBounds offset 32)
      let scratch := paddedPrefix offset frame.scratch ++
        Precompile.wordBytesBE word ++ frame.scratch.drop (offset + 32)
      evalStmts { frame with scratch } rest
  | .revert offset size :: _ =>
      if size == 0 then pure (.reverted [])
      else if offset + size > scratchSize then throw (.scratchBounds offset size)
      else pure (.reverted (paddedPrefix size (frame.scratch.drop offset)))

/-- Run a block with its own local frame and the Solidity frame's scratch
memory. A binding can be read or assigned only if it exists in its scope. -/
def run (stmts : List Stmt) (externals : Array Word) (scratch : List Nat := []) :
    Except Error Result :=
  evalStmts { externals, scratch } stmts

end SolidCore.Solidity.InlineYul
