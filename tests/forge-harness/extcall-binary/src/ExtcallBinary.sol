// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.35;

// EXTCALL-BINARY (call-position Cluster B #7) — an EXTERNAL/member single-return
// call nested inside a BINARY operand. The Executable core represents user calls
// as STATEMENTS, so a call nested in a larger expression must be hoisted into a
// prefix statement binding a temp. The recursive binary/condition hoister only
// recognised INTERNAL ident calls, so any EXTERNAL/member call inside a binary
// (`require(t.balanceOf(a) >= amt)`, `uint y = t.n() + 1`, `while (i < t.limit())`,
// `if (t.ok() && cond)`, `return t.n() + g`, `x = t.n() + 1`) over-rejected even
// though solc accepts every one. The fix extends the SAME hoisting seam: when an
// operand is a single external member call and the other operand is pure, the
// call is lowered via the existing `tryExternalCall` machinery in its source
// position (solc legacy left-to-right order), the result bound to a temp, and the
// operand replaced by the temp. `&&`/`||` with the call on the RIGHT materialise
// the short-circuit as an `ifElse` on the pure-lhs temp so the effectful external
// call is skipped exactly when solc skips it.
//
// The calls here are EXTERNAL self-calls (`this.f(..)`, becoming STATICCALLs), so
// acceptance (lowering) is pinned by importedContractAccepted; the Forge test
// exercises real solc/EVM execution against the deployed contract. The contract
// is self-contained so no user-typed state var blocks import.
interface ILimitReader {
    function limit() external pure returns (uint256);
}

contract ExtcallBinaryHarnessTarget is ILimitReader {
    struct ReadContext {
        ExtcallBinaryHarnessTarget reader;
        uint256 value;
    }

    uint256 private stored = 3;
    uint256 private order;

    // Public single-return helpers used as external self-calls in binary operands.
    function n() public view returns (uint256) {
        return stored; // 3
    }

    function limit() public pure returns (uint256) {
        return 5;
    }

    function smallUniverse() external pure returns (uint248) { return 7; }

    function smallClock(uint248 universe, uint48 stamp) external pure returns (uint48) {
        return uint48(universe) + stamp;
    }

    function literalOverload(uint48) external pure returns (uint256) { return 1; }
    function literalOverload(uint256) external pure returns (uint256) { return 2; }

    function signedOverload(uint256) external pure returns (uint256) { return 1; }
    function signedOverload(int256) external pure returns (uint256) { return 2; }

    function negativeLiteralOverload() external view returns (uint256) {
        return this.signedOverload(-1);
    }

    function explicitLiteralType() external view returns (uint256) {
        return this.literalOverload(uint256(0));
    }

    function literalPayloadLength(bytes calldata data) external pure returns (uint256) {
        return data.length;
    }

    function stringLiteralAsCallBytes() external view returns (uint256) {
        return this.literalPayloadLength("") + this.literalPayloadLength(unicode"é");
    }

    function widenedConditionalArgument(bool first) external view returns (uint48) {
        return this.smallClock(7, first ? 1 : 300);
    }

    function narrowLiteralCall(uint48 deadline) external view returns (uint48) {
        if (deadline == 0) deadline = this.smallClock(this.smallUniverse(), 0) + 10;
        return deadline;
    }

    function concreteReader() external view returns (ExtcallBinaryHarnessTarget) {
        return this;
    }

    function checkImplicitContractResult() external view returns (uint256) {
        ILimitReader reader = this.concreteReader();
        return reader.limit();
    }

    function ok() public pure returns (bool) {
        return true;
    }

    function balanceOf(address a) public pure returns (uint256) {
        a; // silence unused
        return 100;
    }

    // #7a require(...) guard: external call on the LEFT of `>=`, pure on the RIGHT
    // (THE canonical ERC20 balance-guard idiom). Reverts when amt > 100.
    function requireGuard(address a, uint256 amt) external view returns (uint256) {
        require(this.balanceOf(a) >= amt, "insufficient");
        return amt;
    }

    // #7b var-decl init with an external call in a `+` binary (call on the LEFT).
    function varDeclInit() external view returns (uint256) {
        uint256 y = this.n() + 1; // 3 + 1 = 4
        return y;
    }

    // #7c assignment RHS binary with an external call (call on the LEFT).
    function assignRhs() external view returns (uint256) {
        uint256 x = 0;
        x = this.n() + 1; // 4
        return x;
    }

    // #7d while loop-condition with an external call in a `<` binary (call on the
    // RIGHT — exercises the pure-lhs-into-temp path, re-evaluated each iteration).
    function whileCond() external view returns (uint256) {
        uint256 i = 0;
        uint256 acc = 0;
        while (i < this.limit()) {
            acc += i;
            i += 1;
        }
        return acc; // 0 + 1 + 2 + 3 + 4 = 10
    }

    // #7e if-condition with an external call in an `&&` binary (call on the LEFT).
    function ifAnd(bool cond) external view returns (uint256) {
        if (this.ok() && cond) {
            return 1;
        }
        return 0;
    }

    // #7f if-condition with an external call on the RIGHT of `||` (exercises the
    // short-circuit `ifElse` branch: the call is skipped when cond is true).
    function ifOr(bool cond) external view returns (uint256) {
        if (cond || this.ok()) {
            return 1;
        }
        return 0;
    }

    // #7g return with an external call in a `+` binary (call on the LEFT).
    function returnBin(uint256 g) external view returns (uint256) {
        return this.n() + g; // 3 + g
    }

    function tupleInputs() internal pure returns (uint256[3] memory) {
        return [uint256(1), 2, 3];
    }

    function tupleValues(uint256[3] calldata inputs) external pure returns (uint256, uint256) {
        return (inputs[0] + inputs[1], inputs[2] * 2);
    }

    function tupleAssign() external view returns (uint256 a, uint256 b) {
        (a, b) = this.tupleValues(tupleInputs());
    }

    enum Status { None, Ready }
    struct Reading { Status status; uint256 amount; }

    function readStatus(uint256 amount, uint256 minimum) external pure returns (Reading memory) {
        return Reading(amount >= minimum ? Status.Ready : Status.None, amount);
    }

    function checkCallResultField(bool enabled) external returns (uint256) {
        order = 0;
        if (enabled && this.readStatus(this.appendDigit(3), this.appendDigit(4)).status == Status.Ready) {
            return 999;
        }
        return order;
    }

    function tuplePair(uint48 first, uint256 second) external pure returns (bool, uint256) {
        return (first == 3, second);
    }

    function tupleAssignNestedArguments() external returns (bool first, uint256 second) {
        order = 0;
        ExtcallBinaryHarnessTarget receiver = this;
        (first, second) = receiver.tuplePair(uint48(this.appendDigit(3)), this.appendDigit(4));
    }

    function tupleAssignConditional(bool first) external view returns (uint256 a, uint256 b) {
        uint256[3] memory left = [uint256(1), 2, 3];
        uint256[3] memory right = [uint256(4), 5, 6];
        (a, b) = first ? this.tupleValues(left) : this.tupleValues(right);
    }

    function receiver() external returns (ExtcallBinaryHarnessTarget) {
        order = order * 10 + 1;
        return this;
    }

    function argument() internal returns (uint256) {
        order = order * 10 + 2;
        return order;
    }

    function identity(uint256 value) external pure returns (uint256) {
        return value;
    }

    function checkIndexedReceiver(ReadContext calldata context) external view returns (uint256) {
        require(context.reader.identity(context.value) == 7, "unexpected value");
        return context.value;
    }

    function appendDigit(uint256 digit) external returns (uint256) {
        order = order * 10 + digit;
        return order;
    }

    function tupleReturnOrder() external returns (uint256, uint256, uint256) {
        order = 0;
        return (order, this.appendDigit(3), this.appendDigit(4));
    }

    function receiverBeforeArgument() external returns (uint256) {
        order = 0;
        return this.receiver().identity(argument());
    }

    function castReceiverBeforeArgument() external returns (uint256) {
        order = 0;
        return ExtcallBinaryHarnessTarget(address(this.receiver())).identity(argument());
    }

    function discardCallWithConvertedReceiver() external returns (uint256) {
        order = 0;
        ExtcallBinaryHarnessTarget(address(this.receiver())).identity(argument());
        return order;
    }

    function checkedValue(bool fail) external pure returns (uint256) {
        require(!fail, "external call failed");
        return 3;
    }

    function returnConditional(bool skip, bool fail) external view returns (uint256) {
        return skip ? 0 : this.checkedValue(fail);
    }
}
