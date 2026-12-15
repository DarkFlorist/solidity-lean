import SolidCore.Solidity.Checked

/-! Straight-line, side-effect-free Yul word expressions. Reads and writes cross
the Solidity boundary only for checked uint256 locals. No memory or world state. -/
namespace SolidCore.Solidity.WordBlock

inductive Term where
  | lit (n : Nat)
  | var (name : String)
  | mul (a b : Term)
  | sub (a b : Term)
  | lt (a b : Term)
  | not (a : Term)
  | mulmod (a b m : Term)
  deriving Repr

inductive Step where
  | declare (name : String) (rhs : Term)
  | assign (name : String) (rhs : Term)
  deriving Repr

def modulus : Nat := 2^256

def Term.eval (w : Nat) (env : String → Nat) : Term → Nat
  | .lit n => n % w
  | .var name => env name
  | .mul a b => (a.eval w env * b.eval w env) % w
  | .sub a b => (a.eval w env + w - b.eval w env) % w
  | .lt a b => if a.eval w env < b.eval w env then 1 else 0
  | .not a => w - 1 - a.eval w env
  | .mulmod a b m =>
    let v := m.eval w env
    if v = 0 then 0 else (a.eval w env * b.eval w env) % v

def run (w : Nat) (steps : List Step) (env : String → Nat) : String → Nat :=
  steps.foldl (fun state step => match step with
    | .declare name rhs | .assign name rhs =>
      fun key => if key = name then rhs.eval w state else state key) env

private def uintLit (n : Nat) : Expr :=
  .call (.typeName (.uint 256)) [.positional (.literal (.number (toString n)))]

def Term.toExpr : Term → Expr
  | .lit n => uintLit n
  | .var name => .ident name
  | .mul a b => .binary .mul a.toExpr b.toExpr
  | .sub a b => .binary .sub a.toExpr b.toExpr
  | .lt a b => .ternary (.binary .lt a.toExpr b.toExpr) (uintLit 1) (uintLit 0)
  | .not a => .unary .bitNot a.toExpr
  | .mulmod a b m =>
    -- EVM MULMOD returns zero for modulus zero; Solidity's builtin can revert.
    .ternary (.binary .eq m.toExpr (uintLit 0)) (uintLit 0)
      (.call (.ident "mulmod") [.positional a.toExpr, .positional b.toExpr, .positional m.toExpr])

def lower (steps : List Step) : Stmt :=
  .unchecked (.block (steps.map fun step => match step with
    | .declare name rhs => .varDecl [{name := some name, ty := some (.uint 256)}] (some rhs.toExpr)
    | .assign name rhs => .expr (.assign (.ident name) .assign rhs.toExpr)))

end SolidCore.Solidity.WordBlock
