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
  | .error _ => false
  | .ok values => values == #[a, b, a * b / wordModulus, a * b % wordModulus]

#guard agrees 0 0
#guard agrees 13 17
#guard agrees (2 ^ 128) (2 ^ 128)
#guard agrees (wordModulus - 1) (wordModulus - 1)
#guard agrees (wordModulus - 2) (wordModulus - 3)
#guard match run [.assign (.external 0) (.mulmod (.literal 2) (.literal 3) (.literal 0))] #[99] with
  | .ok value => value == #[0]
  | .error _ => false
#guard match run [.assign (.external 1) (.literal 3)] #[99] with
  | .error (.unknownExternal 1) => true
  | _ => false
#guard match run [.declare "x" (.literal 1), .assign (.local "x") (.literal 2)] #[99] with
  | .ok value => value == #[99]
  | .error _ => false
