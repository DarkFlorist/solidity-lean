// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.35;

import "../src/TryCatch.sol";

contract EmptySuccess {
    fallback() external {}
}

contract TryCatchForgeTest {
    function testDiscardedResultStillRequiresValidAbi() public {
        TryCatchHarnessCaller caller = new TryCatchHarnessCaller();
        EmptySuccess empty = new EmptySuccess();
        (bool success, ) = address(caller).call(
            abi.encodeCall(caller.discardResultWithoutTry, (TryCatchHarnessTarget(address(empty))))
        );
        require(!success, "malformed return was accepted");
    }

    function testTryCatchRoutes() public {
        TryCatchHarnessTarget target = new TryCatchHarnessTarget();
        TryCatchHarnessCaller caller = new TryCatchHarnessCaller();

        require(caller.read(target, 4) == 5, "success");
        require(caller.discardResult(target) == 9, "discard result");
        require(caller.discardResultWithoutTry(target) == 9, "discard result without try");
        require(caller.catchError(target) == 3, "error");
        require(caller.catchPanic(target) == 0x12, "panic");
        require(caller.catchRaw(target) == 36, "raw");
        require(caller.bareCatch(target) == 2, "bare");
    }
}
