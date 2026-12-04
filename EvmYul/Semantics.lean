import EvmYul.Operations

import EvmYul.Yul.State
import EvmYul.Yul.Ast
import EvmYul.Yul.Exception
import EvmYul.Yul.PrimOps
import EvmYul.Yul.StateOps

import EvmYul.EVM.State
import EvmYul.EVM.Exception
import EvmYul.EVM.PrimOps
import EvmYul.EVM.StateOps
import EvmYul.Wheels

import EvmYul.UInt256
import EvmYul.StateOps
import EvmYul.SharedStateOps
import EvmYul.MachineStateOps

import EvmYul.SpongeHash.Keccak256

--

import Mathlib.Data.BitVec
import Mathlib.Data.Finmap
import Mathlib.Data.List.Defs
import EvmYul.Data.Stack

import EvmYul.Maps.AccountMap
import EvmYul.Maps.AccountMap

import EvmYul.State.AccountOps
import EvmYul.State.ExecutionEnv
import EvmYul.State.Substate
import EvmYul.State.TransactionOps

import EvmYul.EVM.Exception
import EvmYul.EVM.Gas
import EvmYul.EVM.GasConstants
import EvmYul.EVM.State
import EvmYul.EVM.StateOps
import EvmYul.EVM.Exception
import EvmYul.EVM.Instr
import EvmYul.EVM.PrecompiledContracts

import EvmYul.Operations
import EvmYul.Pretty
import EvmYul.SharedStateOps
import EvmYul.Wheels
import EvmYul.EllipticCurves
import EvmYul.UInt256
import EvmYul.MachineState

--

namespace EvmYul

section Semantics

open Stack

/--
`Transformer` is the primop-evaluating semantic function type for `Yul` and `EVM`.

- `EVM` is `EVM.State → EVM.State` because the arguments are already contained in `EVM.State.stack`.
- `Yul` is `Yul.State × List Literal → Yul.State × Option Literal` because the evaluation of primops in Yul
  does *not* store results within the state.

Both operations happen in their respecitve `.Exception` error monad.
-/
private abbrev Transformer : OperationType → Type
  | .EVM => EVM.Transformer
  | .Yul => Yul.Transformer

private def dispatchInvalid (τ : OperationType) : Transformer τ :=
  match τ with
    | .EVM => λ _ ↦ .error .InvalidInstruction
    | .Yul => λ _ _ ↦ .error Yul.Exception.InvalidInstruction

private def dispatchUnary (τ : OperationType) : Primop.Unary → Transformer τ :=
  match τ with
    | .EVM => EVM.execUnOp
    | .Yul => Yul.execUnOp

private def dispatchBinary (τ : OperationType) : Primop.Binary → Transformer τ :=
  match τ with
    | .EVM => EVM.execBinOp
    | .Yul => Yul.execBinOp

private def dispatchTernary (τ : OperationType) : Primop.Ternary → Transformer τ :=
  match τ with
    | .EVM => EVM.execTriOp
    | .Yul => Yul.execTriOp

private def dispatchQuartiary (τ : OperationType) : Primop.Quaternary → Transformer τ :=
  match τ with
    | .EVM => EVM.execQuadOp
    | .Yul => Yul.execQuadOp

private def dispatchExecutionEnvOp (τ : OperationType) (op : ExecutionEnv τ → UInt256) : Transformer τ :=
  match τ with
    | .EVM => EVM.executionEnvOp op
    | .Yul => Yul.executionEnvOp op

private def dispatchUnaryExecutionEnvOp (τ : OperationType) (op : ExecutionEnv τ → UInt256 → UInt256) : Transformer τ :=
  match τ with
    | .EVM => EVM.unaryExecutionEnvOp op
    | .Yul => Yul.unaryExecutionEnvOp op

private def dispatchMachineStateOp (τ : OperationType) (op : MachineState → UInt256) : Transformer τ :=
  match τ with
    | .EVM => EVM.machineStateOp op
    | .Yul => Yul.machineStateOp op

private def dispatchUnaryStateOp (τ : OperationType) (op : State τ → UInt256 → State τ × UInt256) : Transformer τ :=
  match τ with
    | .EVM => EVM.unaryStateOp op
    | .Yul => Yul.unaryStateOp op

private def dispatchTernaryCopyOp
 (τ : OperationType) (op : SharedState τ → UInt256 → UInt256 → UInt256 → SharedState τ) :
  Transformer τ
:=
  match τ with
    | .EVM => EVM.ternaryCopyOp op
    | .Yul => Yul.ternaryCopyOp op

private def dispatchQuaternaryCopyOp
 (τ : OperationType) (op : SharedState τ → UInt256 → UInt256 → UInt256 → UInt256 → SharedState τ) :
  Transformer τ
:=
  match τ with
    | .EVM => EVM.quaternaryCopyOp op
    | .Yul => Yul.quaternaryCopyOp op

private def dispatchBinaryMachineStateOp
 (τ : OperationType) (op : MachineState → UInt256 → UInt256 → MachineState) :
  Transformer τ
:=
  match τ with
    | .EVM => EVM.binaryMachineStateOp op
    | .Yul => Yul.binaryMachineStateOp op

private def dispatchTernaryMachineStateOp
 (τ : OperationType) (op : MachineState → UInt256 → UInt256 → UInt256 → MachineState) :
  Transformer τ
:=
  match τ with
    | .EVM => EVM.ternaryMachineStateOp op
    | .Yul => Yul.ternaryMachineStateOp op

private def dispatchBinaryMachineStateOp'
 (τ : OperationType) (op : MachineState → UInt256 → UInt256 → UInt256 × MachineState) :
  Transformer τ
:=
  match τ with
    | .EVM => EVM.binaryMachineStateOp' op
    | .Yul => Yul.binaryMachineStateOp' op

private def dispatchBinaryStateOp
 (τ : OperationType) (op : State τ → UInt256 → UInt256 → State τ) :
  Transformer τ
:=
  match τ with
    | .EVM => EVM.binaryStateOp op
    | .Yul => Yul.binaryStateOp op

private def dispatchStateOp (τ : OperationType) (op : State τ → UInt256) : Transformer τ :=
  match τ with
    | .EVM => EVM.stateOp op
    | .Yul => Yul.stateOp op

private def dispatchLog0 (τ : OperationType) : Transformer τ :=
  match τ with
    | .EVM => EVM.log0Op
    | .Yul => Yul.log0Op

private def dispatchLog1 (τ : OperationType) : Transformer τ :=
  match τ with
    | .EVM => EVM.log1Op
    | .Yul => Yul.log1Op

private def dispatchLog2 (τ : OperationType) : Transformer τ :=
  match τ with
    | .EVM => EVM.log2Op
    | .Yul => Yul.log2Op

private def dispatchLog3 (τ : OperationType) : Transformer τ :=
  match τ with
    | .EVM => EVM.log3Op
    | .Yul => Yul.log3Op

private def dispatchLog4 (τ : OperationType) : Transformer τ :=
  match τ with
    | .EVM => EVM.log4Op
    | .Yul => Yul.log4Op

private def L (n : ℕ) := n - n / 64

def dup (n : ℕ) : Transformer .EVM :=
  λ s ↦
  let top := s.stack.take n
  if top.length = n then
    .ok <| s.replaceStackAndIncrPC (top.getLast! :: s.stack)
  else
    .error .StackUnderflow

def swap (n : ℕ) : Transformer .EVM :=
  λ s ↦
  let top := s.stack.take (n + 1)
  let bottom := s.stack.drop (n + 1)
  if List.length top = (n + 1) then
    .ok <| s.replaceStackAndIncrPC (top.getLast! :: top.tail!.dropLast ++ [top.head!] ++ bottom)
  else
    .error .StackUnderflow

private def evmStop : EVM.Transformer :=
  fun evmState =>
    .ok <|
      { evmState with
        toMachineState :=
          (evmState.toMachineState.setReturnData ByteArray.empty).setHReturn
            ByteArray.empty }

private def yulStop : Yul.Transformer :=
  fun yulState _ =>
    .error <|
      Yul.Exception.YulHalt
        (Yul.State.setMachineState
          ((Yul.State.toMachineState yulState).setHReturn ByteArray.empty)
          yulState)
        ⟨0⟩

def selfdestructAccountMap {τ : OperationType}
    (accountMap : AccountMap τ) (source target : AccountAddress)
    (created : Bool) : AccountMap τ :=
  match accountMap.find? source with
  | none =>
      dbg_trace
        "No 'self' found to be destructed; this should probably not be happening;"
        accountMap
  | some sourceAccount =>
      match accountMap.find? target with
      | none =>
          if sourceAccount.balance == ⟨0⟩ then
            accountMap
          else
            accountMap.insert target
                { (default : Account τ) with balance := sourceAccount.balance }
              |>.insert source { sourceAccount with balance := ⟨0⟩ }
      | some targetAccount =>
          if target ≠ source then
            accountMap.insert target
                { targetAccount with
                  balance := targetAccount.balance + sourceAccount.balance }
              |>.insert source { sourceAccount with balance := ⟨0⟩ }
          else if created then
            accountMap.insert target { targetAccount with balance := ⟨0⟩ }
              |>.insert source { sourceAccount with balance := ⟨0⟩ }
          else
            accountMap

def EVM.selfdestructState (evmState : EVM.State) (recipient : UInt256)
    (tail : Stack UInt256) : EVM.State :=
  let source := evmState.executionEnv.codeOwner
  let target : AccountAddress := AccountAddress.ofUInt256 recipient
  let created := evmState.createdAccounts.contains source
  let substate' : Substate :=
    if created then
      { evmState.substate with
        selfDestructSet := evmState.substate.selfDestructSet.insert source
        accessedAccounts := evmState.substate.accessedAccounts.insert target }
    else
      { evmState.substate with
        accessedAccounts := evmState.substate.accessedAccounts.insert target }
  let accountMap' :=
    selfdestructAccountMap evmState.accountMap source target created
  let evmState' := { evmState with accountMap := accountMap', substate := substate' }
  let evmState'' := evmState'.replaceStackAndIncrPC tail
  { evmState'' with
    toMachineState := evmState''.toMachineState.setHReturn ByteArray.empty }

def Yul.selfdestructState (yulState : Yul.State) (recipient : UInt256) :
    Yul.State :=
  let Iₐ := yulState.executionEnv.codeOwner
  let r : AccountAddress := AccountAddress.ofUInt256 recipient
  let created := yulState.toState.createdAccounts.contains Iₐ
  let A' : Substate :=
    if created then
      { yulState.toState.substate with
        selfDestructSet :=
          yulState.toState.substate.selfDestructSet.insert Iₐ
        accessedAccounts :=
          yulState.toState.substate.accessedAccounts.insert r }
    else
      { yulState.toState.substate with
        accessedAccounts :=
          yulState.toState.substate.accessedAccounts.insert r }
  let accountMap' :=
    selfdestructAccountMap yulState.toState.accountMap Iₐ r created
  let yulState' :=
    yulState.setState
      { yulState.toState with accountMap := accountMap', substate := A' }
  yulState'.setMachineState
    (yulState'.toMachineState.setHReturn ByteArray.empty)

def step {τ : OperationType} (op : Operation τ) (arg : Option (UInt256 × Nat) := .none) : Transformer τ :=
  match τ, op with
    -- TODO: Revisit STOP, this is likely not the best way to do it.
    | τ, .STOP =>
      match τ with
      | .EVM => evmStop
      | .Yul => yulStop
    | τ, .ADD =>
      dispatchBinary τ UInt256.add
    | τ, .MUL =>
      dispatchBinary τ UInt256.mul
    | τ, .SUB =>
      dispatchBinary τ UInt256.sub
    | τ, .DIV =>
      dispatchBinary τ UInt256.div
    | τ, .SDIV =>
      dispatchBinary τ UInt256.sdiv
    | τ, .MOD =>
      dispatchBinary τ UInt256.mod
    | τ, .SMOD =>
      dispatchBinary τ UInt256.smod
    | τ, .ADDMOD =>
      dispatchTernary τ UInt256.addMod
    | τ, .MULMOD =>
      dispatchTernary τ UInt256.mulMod
    | τ, .EXP =>
      dispatchBinary τ UInt256.exp
    | τ, .SIGNEXTEND =>
      dispatchBinary τ UInt256.signextend
    | τ, .LT =>
      dispatchBinary τ UInt256.lt
    | τ, .GT =>
      dispatchBinary τ UInt256.gt
    | τ, .SLT =>
      dispatchBinary τ UInt256.slt
    | τ, .SGT =>
      dispatchBinary τ UInt256.sgt
    | τ, .EQ =>
      dispatchBinary τ UInt256.eq
    | τ, .ISZERO =>
      dispatchUnary τ UInt256.isZero
    | τ, .AND =>
      dispatchBinary τ UInt256.land
    | τ, .OR =>
      dispatchBinary τ UInt256.lor
    | τ, .XOR =>
      dispatchBinary τ UInt256.xor
    | τ, .NOT =>
      dispatchUnary τ UInt256.lnot
    | τ, .BYTE =>
      dispatchBinary τ UInt256.byteAt
    | τ, .SHL =>
      dispatchBinary τ (flip UInt256.shiftLeft)
    | τ, .SHR =>
      dispatchBinary τ (flip UInt256.shiftRight)
    | τ, .SAR =>
      dispatchBinary τ UInt256.sar
    | τ, .CLZ =>
      dispatchUnary τ UInt256.clz

    | τ, .KECCAK256 =>
      dispatchBinaryMachineStateOp' τ MachineState.keccak256

    | τ, .ADDRESS =>
      dispatchExecutionEnvOp τ (.ofNat ∘ Fin.val ∘ ExecutionEnv.codeOwner)
    | τ, .BALANCE =>
      dispatchUnaryStateOp τ EvmYul.State.balance
    | τ, .ORIGIN =>
      dispatchExecutionEnvOp τ (.ofNat ∘ Fin.val ∘ ExecutionEnv.sender)
    | τ, .CALLER =>
      dispatchExecutionEnvOp τ (.ofNat ∘ Fin.val ∘ ExecutionEnv.source)
    | τ, .CALLVALUE =>
      dispatchExecutionEnvOp τ ExecutionEnv.weiValue
    | τ, .CALLDATALOAD =>
      dispatchUnaryStateOp τ (λ s v ↦ (s, EvmYul.State.calldataload s v))
    | τ, .CALLDATASIZE =>
      dispatchExecutionEnvOp τ (.ofNat ∘ ByteArray.size ∘ ExecutionEnv.calldata)
    | τ, .CALLDATACOPY =>
      dispatchTernaryCopyOp τ .calldatacopy
    | .EVM, .CODESIZE =>
      dispatchExecutionEnvOp .EVM (.ofNat ∘ ByteArray.size ∘ ExecutionEnv.code)
    | .Yul, .CODESIZE =>
      dispatchExecutionEnvOp .Yul (.ofNat ∘ ByteArray.size ∘ ExecutionEnv.codeBytes)
    | .EVM, .CODECOPY =>
      dispatchTernaryCopyOp .EVM .codeCopy
    | .Yul, .CODECOPY =>
      dispatchTernaryCopyOp .Yul .codeBytesCopy
    | τ, .GASPRICE =>
      dispatchExecutionEnvOp τ (.ofNat ∘ ExecutionEnv.gasPrice)
    | τ, .EXTCODESIZE =>
      dispatchUnaryStateOp τ EvmYul.State.extCodeSize
    | τ, .EXTCODECOPY =>
      dispatchQuaternaryCopyOp τ EvmYul.SharedState.extCodeCopy'
    | τ, .RETURNDATASIZE =>
      dispatchMachineStateOp τ EvmYul.MachineState.returndatasize
    | .EVM, .RETURNDATACOPY =>
            λ evmState ↦
        match evmState.stack.pop3 with
          | some ⟨stack', μ₀, μ₁, μ₂⟩ => do
            if evmState.returnData.size < μ₁.toNat + μ₂.toNat then
              .error .InvalidMemoryAccess
            let mState' := evmState.toMachineState.returndatacopy μ₀ μ₁ μ₂
            let evmState' := {evmState with toMachineState := mState'}
            .ok <| evmState'.replaceStackAndIncrPC stack'
          | _ => .error .StackUnderflow
    | .Yul, .RETURNDATACOPY =>
      λ yulState lits ↦
        match lits with
          | [a, b, c] => do
            if yulState.toSharedState.returnData.size < b.toNat + c.toNat then
              .error .InvalidMemoryAccess
            let mState' := yulState.toSharedState.toMachineState.returndatacopy a b c
            .ok <| (yulState.setMachineState mState', .none)
          | _ => .error .InvalidArguments
    | τ, .EXTCODEHASH => dispatchUnaryStateOp τ EvmYul.State.extCodeHash

    | τ, .BLOCKHASH => dispatchUnaryStateOp τ (λ s v ↦ (s, EvmYul.State.blockHash s v))
    | τ, .COINBASE => dispatchStateOp τ (.ofNat ∘ Fin.val ∘ EvmYul.State.coinBase)
    | τ, .TIMESTAMP =>
      dispatchStateOp τ EvmYul.State.timeStamp
    | τ, .NUMBER => dispatchStateOp τ EvmYul.State.number
    -- "RANDAO is a pseudorandom value generated by validators on the Ethereum consensus layer"
    -- "the details of generating the RANDAO value on the Beacon Chain is beyond the scope of this paper"
    | τ, .PREVRANDAO => dispatchExecutionEnvOp τ EvmYul.prevRandao
    | τ, .GASLIMIT => dispatchStateOp τ EvmYul.State.gasLimit
    | τ, .CHAINID => dispatchStateOp τ EvmYul.State.chainId
    | τ, .SELFBALANCE => dispatchStateOp τ EvmYul.State.selfbalance
    | τ, .BASEFEE => dispatchExecutionEnvOp τ EvmYul.basefee
    | τ, .BLOBHASH => dispatchUnaryExecutionEnvOp τ blobhash
    | τ, .BLOBBASEFEE => dispatchExecutionEnvOp τ EvmYul.ExecutionEnv.getBlobGasprice

    | .EVM, .POP =>
      λ evmState ↦
      match evmState.stack.pop with
        | some ⟨ s , _ ⟩ => .ok <| evmState.replaceStackAndIncrPC s
        | _ => .error .StackUnderflow

    | .EVM, .MLOAD => λ evmState ↦
      match evmState.stack.pop with
        | some ⟨ s , μ₀ ⟩ => Id.run do
          let (v, mState') := evmState.toMachineState.mload μ₀
          let evmState' := {evmState with toMachineState := mState'}
          .ok <| evmState'.replaceStackAndIncrPC (s.push v)
        | _ => .error .StackUnderflow
    | .Yul, .MLOAD => λ yulState lits ↦
        match lits with
          | [a] =>
            let (v, mState') := yulState.toSharedState.toMachineState.mload a
            let yulState' := yulState.setMachineState mState'
            .ok <| (yulState', some v)
          | _ => .error .InvalidArguments
    | τ, .MSTORE =>
      dispatchBinaryMachineStateOp τ MachineState.mstore
    | τ, .MSTORE8 => dispatchBinaryMachineStateOp τ MachineState.mstore8
    | τ, .SLOAD =>
      dispatchUnaryStateOp τ EvmYul.State.sload
    | τ, .SSTORE =>
      dispatchBinaryStateOp τ EvmYul.State.sstore
    | τ, .TLOAD => dispatchUnaryStateOp τ EvmYul.State.tload
    | τ, .TSTORE => dispatchBinaryStateOp τ EvmYul.State.tstore
    | τ, .MSIZE => dispatchMachineStateOp τ MachineState.msize
    | τ, .GAS =>
      dispatchMachineStateOp τ MachineState.gas
    | τ, .MCOPY => dispatchTernaryMachineStateOp τ MachineState.mcopy

    | τ, .LOG0 => dispatchLog0 τ
    | τ, .LOG1 => dispatchLog1 τ
    | τ, .LOG2 => dispatchLog2 τ
    | τ, .LOG3 => dispatchLog3 τ
    | τ, .LOG4 => dispatchLog4 τ
    | .EVM, .RETURN => dispatchBinaryMachineStateOp .EVM MachineState.evmReturn
    | .Yul, .RETURN => λ yulState lits ↦ 
        match (dispatchBinaryMachineStateOp .Yul MachineState.evmReturn) yulState lits with
          | .error e => .error e
          | .ok (s, v) => .error (Yul.Exception.YulHalt s (v.getD ⟨1⟩))
    | .EVM, .REVERT => dispatchBinaryMachineStateOp .EVM MachineState.evmRevert
    | .Yul, .REVERT => λ yulState lits ↦ 
        match (dispatchBinaryMachineStateOp .Yul MachineState.evmRevert) yulState lits with
          | .error e => .error e
          | .ok (s, _) => .error (Yul.Exception.Revert s)
    | .EVM, .SELFDESTRUCT =>
      λ evmState ↦
        match evmState.stack.pop with
          | some ⟨s, recipient⟩ =>
              .ok <| EVM.selfdestructState evmState recipient s
          | _ => .error .StackUnderflow
    | .Yul, .SELFDESTRUCT => λ yulState lits ↦
      match lits with
        | [a] =>
            .error (Yul.Exception.YulHalt (Yul.selfdestructState yulState a) ⟨0⟩)
        | _ => .error .InvalidArguments
    | τ, .INVALID => dispatchInvalid τ
    | .EVM, .Push .PUSH0 => λ evmState =>
        .ok <|
          evmState.replaceStackAndIncrPC (evmState.stack.push ⟨0⟩)
    | .EVM, .Push _ => λ evmState => do
        let some (arg, argWidth) := arg | .error .StackUnderflow
        .ok <| evmState.replaceStackAndIncrPC (evmState.stack.push arg) (pcΔ := argWidth.succ)
    | .EVM, .JUMP => λ evmState => do
        match evmState.stack.pop with
          | some ⟨stack , μ₀⟩ =>
            let newPc := μ₀
            .ok <| {evmState with pc := newPc, stack := stack}
          | _ => .error .StackUnderflow
    | .EVM, .JUMPI => λ evmState => do
        match evmState.stack.pop2 with
          | some ⟨stack , μ₀, μ₁⟩ =>
            let newPc := if μ₁ != ⟨0⟩ then μ₀ else evmState.pc + ⟨1⟩
            .ok <| {evmState with pc := newPc, stack := stack}
          | _ => .error .StackUnderflow
    | .EVM, .PC => λ evmState =>
        .ok <| evmState.replaceStackAndIncrPC (evmState.stack.push evmState.pc)
    | .EVM, .JUMPDEST => λ evmState => do
        .ok <| evmState.incrPC
    | .EVM, .DUP1 => dup 1
    | .EVM, .DUP2 => dup 2
    | .EVM, .DUP3 => dup 3
    | .EVM, .DUP4 => dup 4
    | .EVM, .DUP5 => dup 5
    | .EVM, .DUP6 => dup 6
    | .EVM, .DUP7 => dup 7
    | .EVM, .DUP8 => dup 8
    | .EVM, .DUP9 => dup 9
    | .EVM, .DUP10 => dup 10
    | .EVM, .DUP11 => dup 11
    | .EVM, .DUP12 => dup 12
    | .EVM, .DUP13 => dup 13
    | .EVM, .DUP14 => dup 14
    | .EVM, .DUP15 => dup 15
    | .EVM, .DUP16 => dup 16
    | .EVM, .SWAP1 => swap 1
    | .EVM, .SWAP2 => swap 2
    | .EVM, .SWAP3 => swap 3
    | .EVM, .SWAP4 => swap 4
    | .EVM, .SWAP5 => swap 5
    | .EVM, .SWAP6 => swap 6
    | .EVM, .SWAP7 => swap 7
    | .EVM, .SWAP8 => swap 8
    | .EVM, .SWAP9 => swap 9
    | .EVM, .SWAP10 => swap 10
    | .EVM, .SWAP11 => swap 11
    | .EVM, .SWAP12 => swap 12
    | .EVM, .SWAP13 => swap 13
    | .EVM, .SWAP14 => swap 14
    | .EVM, .SWAP15 => swap 15
    | .EVM, .SWAP16 => swap 16
    | .EVM, _ => λ _ ↦ default
    | .Yul, .POP => λ yulState _ ↦ .ok (yulState, .none) -- POP is a no-op for Yul as it discards the value only as a hint to the compiler.
    | .Yul, _ => λ _ _ ↦ default

theorem EVM.step_selfdestruct_of_stack
    (state : EVM.State) (recipient : UInt256) (tail : Stack UInt256)
    (hStack : state.stack = recipient :: tail) :
    (step (τ := .EVM) .SELFDESTRUCT none) state =
      .ok (EVM.selfdestructState state recipient tail) := by
  cases state with
  | mk shared pc stack execLength =>
      simp at hStack
      subst stack
      rfl

end Semantics

end EvmYul
