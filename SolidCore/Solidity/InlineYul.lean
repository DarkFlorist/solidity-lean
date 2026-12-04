import SolidCore.Solidity.Shared.Word

/-! Straight-line inline Yul word operations. The enclosing Solidity
interpreter supplies the external word bindings. Yul declarations remain
local to the assembly block. -/
namespace SolidCore.Solidity.InlineYul

open Shared

inductive Ref where
  | local (name : String)
  | external (index : Nat)
  deriving Repr

inductive BinaryOp where
  | add | sub | mul | div | lt | gt
  deriving Repr

def BinaryOp.eval : BinaryOp → Word → Word → Word
  | .add => addWord
  | .sub => subWord
  | .mul => mulWord
  | .div => divWord
  | .lt => ltWord
  | .gt => gtWord

inductive Expr where
  | literal (value : Word)
  | read (ref : Ref)
  | bitNot (value : Expr)
  | binary (op : BinaryOp) (left right : Expr)
  | mulmod (left right modulus : Expr)
  deriving Repr

inductive Stmt where
  | declare (name : String) (value : Expr)
  | assign (target : Ref) (value : Expr)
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
  deriving Repr

private structure Frame where
  locals : Bindings := []
  externals : Array Word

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
  | .binary op left right => do
      let r ← right.eval frame
      let l ← left.eval frame
      pure (op.eval l r)
  | .mulmod left right modulus => do
      let m ← modulus.eval frame
      let r ← right.eval frame
      let l ← left.eval frame
      pure (mulmodWord l r m)

private def Stmt.eval (frame : Frame) : Stmt → Except Error Frame
  | .declare name value => do
      if (frame.locals.lookup name).isSome then
        throw (.duplicateLocal name)
      let word ← value.eval frame
      pure { frame with locals := (name, word) :: frame.locals }
  | .assign target value => do
      let word ← value.eval frame
      frame.assign target word

/-- Run a block with its own local frame and return the updated Solidity
bindings. A binding can be read or assigned only if it exists in its scope. -/
def run (stmts : List Stmt) (externals : Array Word) : Except Error (Array Word) := do
  let frame ← stmts.foldlM (fun frame stmt => Stmt.eval frame stmt) { externals := externals }
  pure frame.externals

end SolidCore.Solidity.InlineYul
