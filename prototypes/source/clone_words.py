"""Replay ABI-word clone binding reads against a delegatecalled implementation.

The library is the word reader of Zoltar's SecurityPoolBoundClones at main
(4e35331bcc): its source offset adds a library constant to a scaled index.
"""

import argparse
from pathlib import Path
import subprocess
import tempfile

from assembly import lower_assembly
from muldiv import compile_solc, importer, replay, ROOT
from project import project

SOURCE = """
pragma solidity 0.8.35;
library SecurityPoolBoundClones {
    uint256 internal constant FORWARDER_LENGTH = 45;
    function word(uint256 index, uint256 count) internal view returns (uint256 value) {
        require(index < count && address(this).code.length == FORWARDER_LENGTH + count * 32, 'Module requires a clone');
        assembly ('memory-safe') {
            extcodecopy(address(), 0, add(FORWARDER_LENGTH, mul(index, 32)), 32)
            value := mload(0)
        }
    }
    function boundAddress(uint256 index, uint256 count) internal view returns (address) {
        return address(uint160(word(index, count)));
    }
}
contract BindingProbe {
    function word(uint256 index, uint256 count) external view returns (uint256) {
        return SecurityPoolBoundClones.word(index, count);
    }
    function boundAddress(uint256 index, uint256 count) external view returns (address) {
        return SecurityPoolBoundClones.boundAddress(index, count);
    }
}
"""
REASON = 'Module requires a clone'


def run(compiler, anvil):
    result = compile_solc(
        compiler,
        {'Words.sol': SOURCE},
        {'*': {'': ['ast'], 'BindingProbe': ['evm.deployedBytecode.object', 'evm.methodIdentifiers']}},
    )
    target = lower_assembly(project(result['sources']['Words.sol']['ast'], 'BindingProbe'))
    module = importer.render_module(target, 'Words.sol', 'BindingProbe', 'SolidCore.Solidity.Words', True)
    evm = result['contracts']['Words.sol']['BindingProbe']['evm']
    implementation = '11' * 20
    clone = '0x' + '22' * 20
    prefix = bytes.fromhex('363d3d373d3d3d363d73' + implementation + '5af43d82803e903d91602b57fd5bf3')
    selectors = evm['methodIdentifiers']
    tests = []
    with replay.local_chain(anvil) as url:
        replay.rpc(url, 'anvil_setCode', ['0x' + implementation, '0x' + evm['deployedBytecode']['object']])
        for count in (1, 3):
            for payload in (bytes(32 * count), bytes(range(32 * count)), bytes([255]) * (32 * count),
                            bytes(32 * count - 1), bytes(32 * count + 1)):
                code = prefix + payload
                replay.rpc(url, 'anvil_setCode', [clone, '0x' + code.hex()])
                for method in ('word', 'boundAddress'):
                    for index in (0, count - 1, count, 2**251):
                        data = '0x' + selectors[f'{method}(uint256,uint256)'] + f'{index:064x}{count:064x}'
                        try:
                            output = replay.rpc(url, 'eth_call', [{'to': clone, 'data': data}, 'latest'])
                        except RuntimeError as exc:
                            raw = REASON.encode()
                            expected = ('0x08c379a0' + f'{32:064x}{len(raw):064x}'
                                        + raw.hex().ljust(((len(raw) + 31) // 32) * 64, '0'))
                            if exc.args[0]['data'] != expected:
                                raise
                            outcome = 'error ' + REASON
                        else:
                            outcome = f'ok {int(output, 16)}'
                        tests.append((method, code, [index, count], outcome))
    with tempfile.TemporaryDirectory() as tmp:
        script = Path(tmp) / 'Words.lean'
        script.write_text(
            'import SolidCore.Solidity.Checked\n'
            + module
            + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract Words.importedSourceUnit "BindingProbe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  for (method, code, args, expected) in (["""
            + ',\n'.join(f'("{m}", {list(code)}, {args}, "{o}")' for m, code, args, o in tests)
            + """] : List (String × List Nat × List Nat × String)) do
    let ctx := {Source.Context.empty with self := 2, accountCodes := [(2,code)]}
    let result := TypeCheck.CheckedContract.callFunctionWithContext 50000 c method ctx
      Source.State.empty (args.map Source.Value.word)
    let actual ← match result with
      | .ok (.returned _ [.word w]) => pure ("ok " ++ toString w)
      | .ok (.reverted _ (.error e)) => pure ("error " ++ e)
      | r => throw (IO.userError (reprStr r))
    unless actual == expected do throw (IO.userError s!"{method} {args}: {actual} vs {expected}")
"""
        )
        subprocess.run(['lake', 'env', 'lean', '-DmaxRecDepth=16384', '--run', script], cwd=ROOT, check=True)
    print(f'{len(tests)} clone word calls matched checked SolidCore and Anvil')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--solc', default='solc')
    cli.add_argument('--anvil', default='anvil')
    args = cli.parse_args()
    run(args.solc, args.anvil)
