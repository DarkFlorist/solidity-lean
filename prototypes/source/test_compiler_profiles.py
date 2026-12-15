"""Check the analyzed-compiler profiles against real solc output.

The 0.8.39 end-to-end case needs that compiler; point `SOLC_0_8_39` at it.
"""

import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from muldiv import ROOT, compile_solc, importer

SOURCE = """
pragma solidity 0.8.39;
contract Profile {
    uint256 stored;
    function bump(uint256 x) external returns (uint256) {
        stored += x;
        return stored * 2;
    }
}
"""


def run_lean(text, *, run):
    with tempfile.TemporaryDirectory() as tmp:
        script = Path(tmp) / 'Profile.lean'
        script.write_text(text)
        return subprocess.run(
            ['lake', 'env', 'lean', *(['--run'] if run else []), script],
            cwd=ROOT, text=True, capture_output=True,
        )


class CompilerProfileTests(unittest.TestCase):
    def test_pragmas_checked_against_each_profile(self):
        result = run_lean("""
import SolidCore.Solidity.Checked
open SolidCore.Solidity
def accepts (older newer : Bool) (pragma : String) : Bool :=
  (TypeCheck.SourceUnit.check
    {items := [.pragma "solidity" pragma], analyzedSolc028 := older, analyzedSolc039 := newer}).isOk
#guard accepts false true "0.8.39"
#guard accepts false true "=0.8.39"
#guard accepts false true "^0.8.20"
#guard accepts false true ">=0.8.36 <0.9.0"
#guard !accepts false true "0.8.35"
#guard !accepts false true "<0.8.39"
#guard !accepts false false "0.8.39"
#guard !accepts true false "0.8.39"
#guard accepts false false "=0.8.35"
#guard accepts true false "=0.8.28"
-- One source cannot be analyzed by two compilers.
#guard !accepts true true "^0.8.20"
""", run=False)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_solc_0_8_39_source_imports_checks_and_runs(self):
        compiler = os.environ.get('SOLC_0_8_39')
        if not compiler:
            self.skipTest('SOLC_0_8_39 is not set')
        version = subprocess.check_output([compiler, '--version'], text=True)
        self.assertIn('0.8.39+commit.ce47f2c8', version)
        ast = compile_solc(compiler, {'P.sol': SOURCE}, {'*': {'': ['ast']}})[
            'sources']['P.sol']['ast']
        harness = """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract ProfileTest.importedSourceUnit "Profile" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  match TypeCheck.CheckedContract.call 10000 c (.name "bump") Source.State.empty [.word 21] with
  | .ok (.returned _ [.word got]) =>
    unless got == 42 do throw (IO.userError s!"wrong result {got}")
  | r => throw (IO.userError (reprStr r))
"""

        def model(**profile):
            return ('import SolidCore.Solidity.Checked\n' + importer.render_module(
                ast, 'P.sol', 'Profile', 'SolidCore.Solidity.ProfileTest', True, **profile)
                + harness)

        accepted = run_lean(model(analyzed_solc_039=True), run=True)
        self.assertEqual(accepted.returncode, 0, accepted.stdout + accepted.stderr)
        # The same analyzed bytes are not 0.8.35 output: the default profile rejects the pragma.
        rejected = run_lean(model(), run=True)
        self.assertNotEqual(rejected.returncode, 0)
        self.assertIn('source solidity pragma version', rejected.stdout + rejected.stderr)
        with self.assertRaises(importer.ImportError):
            importer.render_module(ast, 'P.sol', 'Profile', 'X', True,
                                   analyzed_solc_028=True, analyzed_solc_039=True)


if __name__ == '__main__':
    unittest.main()
