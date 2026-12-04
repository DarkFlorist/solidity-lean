import SolidCore.Solidity.Interpreter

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
