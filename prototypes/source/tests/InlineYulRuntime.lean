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

private def checksPanicBytes : Bool :=
  let context := Context.empty
  let runtime := (Runtime.ofState State.empty).declareLocal "code" (.word 0x11)
  let assembly : InlineYul.Block :=
    { externals := ["code"]
      body := [.mstore 0 (.literal 0x4e487b71), .mstore 32 (.read (.external 0)), .revert 28 36] }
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
