"""Replay SafeERC20's bounded CALL with explicitly initialized EVM scratch bytes."""

import argparse
import ast
from pathlib import Path
import subprocess
import tempfile

from assembly import Unsupported, lower_assembly
from muldiv import ROOT, compile_solc, importer, replay


def run(repo, compiler, anvil):
    path = (
        repo
        / 'solidity/contracts/statoblast/openOracle/openzeppelin/contracts/token/ERC20/utils/SafeERC20.sol'
    )

    # Isolate the verbatim assembly block from this repository's vendored helper.
    def assembly_block(method):
        source = path.read_text().split(f'function {method}(', 1)[1]
        start = source.index('assembly')
        return source[start : source.index('\n\t\t}', start) + 4]

    block = assembly_block('_callOptionalReturnBool')
    wrapper = (
        """pragma solidity 0.8.35; interface IERC20 {}
contract Scratch {
    function probe(IERC20 token,bytes memory data,uint prior) external returns(bool success,uint returnSize,uint returnValue) {
"""
        + block
        + '\n}}'
    )
    outputs = {
        '*': {
            '': ['ast'],
            'Scratch': ['evm.deployedBytecode.object', 'evm.methodIdentifiers'],
        }
    }
    unit = compile_solc(
        compiler,
        {
            'S.sol': wrapper.replace(
                'function probe(', 'uint[] words; function probe(', 1
            ).replace(
                "assembly ('memory-safe') {",
                "words.push(prior); assembly ('memory-safe') {",
                1,
            )
        },
        outputs,
    )
    try:
        lower_assembly(unit['sources']['S.sol']['ast'])
    except Unsupported as exc:
        if 'memory before the assembly block' not in str(exc):
            raise
    else:
        raise AssertionError('accepted an untracked scratch word')
    wrapper = wrapper.replace(
        "assembly ('memory-safe') {", "assembly ('memory-safe') { mstore(0,prior)"
    )
    helper = (
        """
    function inherited(IERC20 token,bytes memory data,uint prior) external returns(bool,uint,uint) {
        assembly ("memory-safe"){mstore(0,prior)}
        return inner(token,data);
    }
    function inner(IERC20 token,bytes memory data) private returns(bool success,uint returnSize,uint returnValue) {
"""
        + block
        + '\n}'
    )
    strict = (
        """
    mapping(uint=>uint) private history;
    function mapped(IERC20 token,bytes memory data,uint prior) external returns(bool,uint,uint) {
        history[prior]=7;
        return inner(token,data);
    }
    function bubbling(IERC20 token,bytes memory data,uint prior) external returns(bool,uint,uint) {
        assembly ("memory-safe"){mstore(0,prior)}
        return checked(token,data);
    }
    function checked(IERC20 token,bytes memory data) private returns(bool,uint,uint) {
        uint returnSize; uint returnValue;
"""
        + assembly_block('_callOptionalReturn')
        + '\nreturn(true,returnSize,returnValue);}'
    )
    wrapper = wrapper[:-1] + helper + strict + '\n}'
    unsafe = (
        wrapper[:-1]
        + 'uint[] words; function unknown(IERC20 t,bytes memory b) external returns(bool,uint,uint){words.push(7);return inner(t,b);}}'
    )
    try:
        lower_assembly(
            compile_solc(compiler, {'S.sol': unsafe}, outputs)['sources']['S.sol'][
                'ast'
            ]
        )
    except Unsupported as exc:
        if 'memory before the assembly block' not in str(exc):
            raise
    else:
        raise AssertionError('untracked second caller reached the scratch read')
    unit = compile_solc(compiler, {'S.sol': wrapper}, outputs)
    model = importer.render_module(
        lower_assembly(unit['sources']['S.sol']['ast']),
        'S.sol',
        'Scratch',
        'SolidCore.Solidity.ScratchCall',
        True,
    )
    evm = unit['contracts']['S.sol']['Scratch']['evm']
    addr, token = [f'0x{i:040x}' for i in [4096, 8192]]

    def word(n):
        return n.to_bytes(32, 'big')

    payload = b'\xa1\xb2'
    rows = []
    with replay.local_chain(anvil) as url:
        replay.rpc(
            url, 'anvil_setCode', [addr, '0x' + evm['deployedBytecode']['object']]
        )
        for ok in [True, False]:
            for size in [0, 1, 31, 32, 33]:
                # Return the requested prefix of 32 ff bytes followed by a zero.
                code = (
                    '0x60001960005260' + f'{size:02x}' + '6000' + ('f3' if ok else 'fd')
                )
                replay.rpc(url, 'anvil_setCode', [token, code])
                reply = (bytes([255]) * 32 + b'\0')[:size]
                for prior in [0, 1, 2**255 + 19]:
                    for method in ('probe', 'inherited', 'bubbling', 'mapped'):
                        data = (
                            bytes.fromhex(
                                evm['methodIdentifiers'][
                                    f'{method}(address,bytes,uint256)'
                                ]
                            )
                            + word(8192)
                            + word(96)
                            + word(prior)
                            + word(2)
                            + payload.ljust(32, b'\0')
                        )
                        try:
                            out = bytes.fromhex(
                                replay.rpc(
                                    url,
                                    'eth_call',
                                    [{'to': addr, 'data': '0x' + data.hex()}, 'latest'],
                                )[2:]
                            )
                        except RuntimeError as exc:
                            if (
                                ok
                                or method != 'bubbling'
                                or ast.literal_eval(str(exc)).get('data')
                                != '0x' + reply.hex()
                            ):
                                raise
                            out = None
                        want = int.from_bytes(
                            reply[:32] + word(prior)[len(reply[:32]) :], 'big'
                        )
                        if out != (
                            None
                            if method == 'bubbling' and not ok
                            else word(ok) + word(size) + word(want)
                        ):
                            raise AssertionError((method, ok, size, prior, out))
                        rows.append(
                            f'("{method}",{prior},{str(ok).lower()},{list(reply)},{want})'
                        )
    with tempfile.TemporaryDirectory() as tmp:
        script = Path(tmp) / 'Scratch.lean'
        script.write_text(
            'import SolidCore.Solidity.Checked\n'
            + model
            + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract ScratchCall.importedSourceUnit "Scratch" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  for (method,prior,ok,output,want) in (["""
            + ',\n'.join(rows)
            + """] : List (String × Nat × Bool × List Nat × Nat)) do
    let some tree := Source.ABI.Contract.callWithSelfDispatch 20000 c.core (.name method) Source.State.empty [.word 8192,.bytes [161,178],.word prior] | throw (IO.userError "missing function")
    let .request (.resource .gas) k := tree | throw (IO.userError "missing CALL gas query")
    let responder := Source.responderOfResults [{kind := .call,target := 8192,calldata := [161,178],gas? := some 50000,success := ok,output}] []
    match Source.SolI.runWith responder (k (Source.wordToU256 50000)) with
    | .ok (.returned _ [.word s,.word size,.word v]) =>
      unless (!(method == "bubbling") || ok) && (s == (if ok then 1 else 0)) && size == output.length && v == want do throw (IO.userError s!"wrong prefix {size}, {v}")
    | .ok (.reverted _ why) =>
      unless method == "bubbling" && !ok && Source.ABI.Contract.encodeRevertData? c.core why == some output do throw (IO.userError s!"wrong bubble {repr why}")
    | _ => throw (IO.userError "wrong call or result")
"""
        )
        subprocess.run(
            ['lake', 'env', 'lean', '-DmaxRecDepth=16384', '--run', script],
            cwd=ROOT,
            check=True,
        )
    print(f'{len(rows)} bounded SafeERC20 CALL results matched Anvil')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repo', type=Path)
    parser.add_argument('--solc', required=True)
    parser.add_argument('--anvil', required=True)
    args = parser.parse_args()
    run(args.repo, args.solc, args.anvil)
