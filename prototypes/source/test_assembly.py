"""Check the boundaries of source rewrites against actual analyzed Solidity."""

import copy
from pathlib import Path
import subprocess
import tempfile
import sys
import unittest

from assembly import Unsupported, lower_assembly, walk
from muldiv import ROOT, compile_solc, importer
from project import project

compiler = 'solc'


class AssemblyTests(unittest.TestCase):
    def setUp(self):
        self.ast = compile_solc(
            compiler,
            {
                'Test.sol': """
pragma solidity 0.8.35;
contract T {
    function bubble(bytes memory a, bytes memory b) public pure {
        assembly { revert(add(a, 32), mload(a)) }
    }
    function panic(uint256 code) public pure {
        assembly { mstore(0, 0x4e487b71) mstore(32, code) revert(28,36) }
    }
}
"""
            },
            {'*': {'': ['ast']}},
        )['sources']['Test.sol']['ast']

    def test_exact_pragmas_checked_against_selected_compiler(self):
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / 'Pragmas.lean'
            script.write_text("""
import SolidCore.Solidity.Checked
open SolidCore.Solidity
def accepts (older : Bool) (pragma : String) : Bool :=
  (TypeCheck.SourceUnit.check {items := [.pragma "solidity" pragma], analyzedSolc028 := older}).isOk
#guard accepts true "=0.8.28>=0.4.16>=0.6.2^0.8.20"
#guard !accepts false "=0.8.28>=0.4.16>=0.6.2^0.8.20"
#guard accepts false "=0.8.35"
#guard !accepts true "=0.8.35"
#guard !accepts true ">=0.8.29"
#guard !accepts true "broken"
""")
            subprocess.run(['lake', 'env', 'lean', script], cwd=ROOT, check=True)

    def test_scratch_word_overlays_and_uninitialized_reads(self):
        source = """
pragma solidity 0.8.35;
contract Scratch {
    function read(uint x, uint y) external pure returns(uint result) {
        assembly {
            mstore(0,x)
            mstore(32,y)
            mstore8(32,0x101)
            result := mload(1)
        }
    }
}
"""

        def analyze(text):
            return compile_solc(compiler, {'P.sol': text}, {'*': {'': ['ast']}})[
                'sources'
            ]['P.sol']['ast']

        for changed in [
            source.replace('mstore(0,x)', ''),
            source.replace('mload(1)', 'mload(33)'),
            source.replace('mstore8(32', 'mstore8(64'),
        ]:
            with self.assertRaises(Unsupported):
                lower_assembly(analyze(changed))
        model = importer.render_module(
            lower_assembly(analyze(source)),
            'P.sol',
            'Scratch',
            'SolidCore.Solidity.ScratchTest',
            True,
        )
        with tempfile.TemporaryDirectory() as tmp:
            test = Path(tmp) / 'Scratch.lean'
            test.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract ScratchTest.importedSourceUnit "Scratch" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  for x in [0,19,2^255,2^256-1] do
    match TypeCheck.CheckedContract.call 10000 c (.name "read") Source.State.empty [.word x,.word (2^256-1)] with
    | .ok (.returned _ [.word got]) =>
      unless got == (x*256+1) % (2^256) do throw (IO.userError s!"wrong scratch word {got}")
    | r => throw (IO.userError (reprStr r))
"""
            )
            subprocess.run(['lake', 'env', 'lean', '--run', test], cwd=ROOT, check=True)

    def test_exact_intrinsics(self):
        names = [
            d['name']
            for d in walk(lower_assembly(self.ast))
            if d.get('nodeType') == 'ErrorDefinition'
        ]
        self.assertEqual(names, ['#yul.panic', '#yul.rethrow'])

    def test_rethrow_requires_exact_pointer_and_extent(self):
        for variant in ['offset', 'distinct', 'slot']:
            with self.subTest(variant=variant):
                ast = copy.deepcopy(self.ast)
                block = next(
                    d for d in walk(ast) if d.get('nodeType') == 'InlineAssembly'
                )
                ptr, size = block['AST']['statements'][0]['expression']['arguments']
                if variant == 'offset':
                    ptr['arguments'][1]['value'] = '31'
                elif variant == 'slot':
                    block['externalReferences'][0]['isSlot'] = True
                else:
                    second = size['arguments'][0]
                    second['name'] = 'b'
                    ref = next(
                        r
                        for r in block['externalReferences']
                        if r['src'] == second['src']
                    )
                    ref['declaration'] = next(
                        d['id']
                        for d in walk(ast)
                        if d.get('nodeType') == 'VariableDeclaration'
                        and d['name'] == 'b'
                    )
                with self.assertRaises(Unsupported):
                    lower_assembly(ast)

    def test_fallback_requires_exact_gate_call_and_terminal_copy(self):
        proxy = """
pragma solidity 0.8.35;
contract Proxy {
    fallback() external {
        uint s1 = 1; uint s2 = 2; uint s3 = 3;
        address target = address(42);
        assembly ("memory-safe") {
            let s := shr(224,calldataload(0))
            if iszero(or(or(eq(s,s1),eq(s,s2)),eq(s,s3))) { revert(0,0) }
            let p := mload(64)
            calldatacopy(p,0,calldatasize())
            if iszero(delegatecall(gas(),target,p,calldatasize(),0,0)) {
                returndatacopy(p,0,returndatasize())
                revert(p,returndatasize())
            }
            returndatacopy(p,0,returndatasize())
            return(p,returndatasize())
        }
    }
}
"""
        for before, after in [
            ('shr(224', 'shr(223'),
            ('eq(s,s3)', 'eq(s,s2)'),
            ('calldatacopy(p,0', 'calldatacopy(p,1'),
            ('delegatecall(gas()', 'delegatecall(1000'),
            ('return(p,returndatasize())', 'return(0,returndatasize())'),
        ]:
            with self.subTest(before=before):
                ast = compile_solc(
                    compiler,
                    {'P.sol': proxy.replace(before, after)},
                    {'*': {'': ['ast']}},
                )['sources']['P.sol']['ast']
                with self.assertRaises(Unsupported):
                    lower_assembly(ast)

    def test_log4_reads_the_whole_payload_and_direct_topic_bindings(self):
        source = """
pragma solidity 0.8.35;
contract T {
    function log(bytes memory data, bytes memory other, bytes32 sig, uint a, uint b, address who) external {
        assembly { log4(add(data,32),mload(data),sig,a,b,who) }
    }
}
"""
        for before, after in [
            ('add(data,32)', 'add(data,31)'),
            ('mload(data)', 'mload(other)'),
            ('sig,a,b,who', 'sig,a,b,add(who,1)'),
            ('bytes memory data', 'bytes calldata data'),
        ]:
            with self.subTest(before=before):
                # calldata uses .offset, and therefore is a different Yul binding.
                changed = source.replace(before, after)
                if after == 'bytes calldata data':
                    changed = changed.replace(
                        'add(data,32)', 'add(data.offset,32)'
                    ).replace('mload(data)', 'mload(data.offset)')
                ast = compile_solc(compiler, {'L.sol': changed}, {'*': {'': ['ast']}})[
                    'sources'
                ]['L.sol']['ast']
                with self.assertRaises(Unsupported):
                    lower_assembly(ast)

    def test_panic_requires_exact_payload(self):
        block = [d for d in walk(self.ast) if d.get('nodeType') == 'InlineAssembly'][1]
        block['AST']['statements'][-1]['expression']['arguments'][1]['value'] = '35'
        with self.assertRaises(Unsupported):
            lower_assembly(self.ast)


class CodeCopyTests(unittest.TestCase):
    def test_code_tail_copy_boundaries(self):
        source = """
pragma solidity 0.8.35;
contract T {
    function read(address a, address b) external view returns(bytes memory out) {
        uint l = a.code.length;
        uint r = b.code.length;
        out = new bytes(l + r - 2);
        assembly ("memory-safe") {
            extcodecopy(a, add(out, 32), 1, sub(l, 1))
            extcodecopy(b, add(add(out, 31), l), 1, sub(r, 1))
        }
    }
}
"""
        for before, after in (
            ('sub(r, 1)', 'sub(l, 1)'),
            ('out, 31', 'out, 32'),
            ('b, add(add', 'a, add(add'),
            ('l + r - 2', 'l + r - 1'),
            ('b.code.length', 'a.code.length'),
        ):
            with self.subTest(before=before, after=after):
                ast = compile_solc(
                    compiler,
                    {'T.sol': source.replace(before, after)},
                    {'*': {'': ['ast']}},
                )['sources']['T.sol']['ast']
                with self.assertRaises(Unsupported):
                    lower_assembly(ast)

    def test_partial_copy_and_wrong_shift_stay_unsupported(self):
        source = """
pragma solidity 0.8.35;
contract T {
    function read(uint offset) external view returns (address binding) {
        assembly ("memory-safe") {
            extcodecopy(address(), 0, offset, 20)
            binding := shr(96, mload(0))
        }
    }
}
"""
        for changed in (
            source.replace('offset, 20', 'offset, 19'),
            source.replace('shr(96', 'shr(88'),
            source.replace('mload(0)', 'mload(1)'),
        ):
            ast = compile_solc(compiler, {'C.sol': changed}, {'*': {'': ['ast']}})[
                'sources'
            ]['C.sol']['ast']
            with self.assertRaises(Unsupported):
                lower_assembly(ast)


    def test_clone_word_offset_from_library_constant(self):
        source = """
pragma solidity 0.8.35;
library Clones {
    uint256 internal constant FORWARDER_LENGTH = 45;
    function word(uint256 index, uint256 count) internal view returns (uint256 value) {
        require(index < count && address(this).code.length == FORWARDER_LENGTH + count * 32, 'Module requires a clone');
        assembly ('memory-safe') {
            extcodecopy(address(), 0, add(FORWARDER_LENGTH, mul(index, 32)), 32)
            value := mload(0)
        }
    }
    function raw(uint256 index) internal view returns (uint256 value) {
        assembly ('memory-safe') {
            extcodecopy(address(), 0, add(FORWARDER_LENGTH, mul(index, 32)), 32)
            value := mload(0)
        }
    }
}
contract Probe {
    function word(uint256 index, uint256 count) external view returns (uint256) { return Clones.word(index, count); }
    function raw(uint256 index) external view returns (uint256) { return Clones.raw(index); }
}
"""

        def analyze(text):
            return compile_solc(compiler, {'P.sol': text}, {'*': {'': ['ast']}})[
                'sources'
            ]['P.sol']['ast']

        for before, after in (
            ('add(FORWARDER_LENGTH, mul(index, 32))', 'sub(FORWARDER_LENGTH, mul(index, 32))'),
            ('add(FORWARDER_LENGTH, mul(index, 32))', 'add(FORWARDER_LENGTH, exp(index, 2))'),
            ('FORWARDER_LENGTH = 45;', 'FORWARDER_LENGTH = 40 + 5;'),
            ('uint256 internal constant FORWARDER_LENGTH', 'uint128 internal constant FORWARDER_LENGTH'),
            ('value := mload(0)\n        }\n    }\n    function raw', 'value := mload(1)\n        }\n    }\n    function raw'),
        ):
            with self.subTest(before=before, after=after):
                changed = source.replace(before, after, 1)
                self.assertNotEqual(changed, source)
                with self.assertRaises(Unsupported):
                    lower_assembly(project(analyze(changed), 'Probe'))
        model = importer.render_module(
            lower_assembly(project(analyze(source), 'Probe')),
            'P.sol', 'Probe', 'SolidCore.Solidity.CloneWordTest', True,
        )
        self.assertNotIn('InlineAssembly', model)
        prefix = bytes(range(1, 46))
        payloads = [bytes(64), bytes(range(64)), bytes([255]) * 64, bytes(63), bytes(96)]
        word = lambda code, at: int.from_bytes((code + bytes(at + 32))[at:at + 32], 'big')
        cases = []
        for payload in payloads:
            code = prefix + payload
            for index in (0, 1, 2):
                ok = index < 2 and len(code) == 45 + 2 * 32
                expected = f'ok {word(code, 45 + 32 * index)}' if ok else 'error Module requires a clone'
                cases.append(('word', code, [index, 2], expected))
            # Yul wraps the offset modulo 2^256; past the end, EXTCODECOPY reads zeros.
            for index in (0, 3, 2**251, 2**256 - 1):
                at = (45 + 32 * index) % 2**256
                cases.append(('raw', code, [index], f'ok {word(code, at) if at < len(code) else 0}'))
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / 'CloneWord.lean'
            script.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract CloneWordTest.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  for (method, code, args, expected) in (["""
                + ',\n'.join(f'("{m}", {list(code)}, {args}, "{e}")' for m, code, args, e in cases)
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
            subprocess.run(
                ['lake', 'env', 'lean', '-DmaxRecDepth=16384', '--run', script],
                cwd=ROOT, check=True,
            )

    def test_constructor_empty_revert_discards_writes(self):
        source = """
pragma solidity 0.8.35;
contract Reverting {
    uint256 public marker;
    constructor() {
        marker = 1;
        assembly ('memory-safe') {
            revert(0, 0)
        }
    }
}
"""

        def analyze(text):
            return compile_solc(compiler, {'R.sol': text}, {'*': {'': ['ast']}})[
                'sources'
            ]['R.sol']['ast']

        for before, after in (('revert(0, 0)', 'revert(0, 1)'), ('revert(0, 0)', 'revert(1, 0)'),
                              ('revert(0, 0)', 'revert(0, 0) revert(0, 0)')):
            with self.subTest(after=after):
                with self.assertRaises(Unsupported):
                    lower_assembly(project(analyze(source.replace(before, after)), 'Reverting'))
        target = lower_assembly(project(analyze(source), 'Reverting'))
        self.assertFalse(any(x.get('nodeType') == 'InlineAssembly' for x in walk(target)))
        model = importer.render_module(target, 'R.sol', 'Reverting', 'SolidCore.Solidity.EmptyRevertTest', True)
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / 'EmptyRevert.lean'
            script.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract EmptyRevertTest.importedSourceUnit "Reverting" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  match TypeCheck.CheckedContract.constructFrom 10000 c Source.State.empty 0 0 [] with
  | .ok (.reverted _ .empty) => pure ()
  | r => throw (IO.userError (reprStr r))
"""
            )
            subprocess.run(['lake', 'env', 'lean', '--run', script], cwd=ROOT, check=True)


class MemoryPatternTests(unittest.TestCase):
    def analyzed(self, body):
        source = 'pragma solidity 0.8.35; contract T { ' + body + ' }'
        return compile_solc(compiler, {'T.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['T.sol']['ast']

    def test_split_copy_requires_exact_source_length_and_fresh_slices(self):
        sample = """
function split(bytes memory data) public pure returns(bytes memory,bytes memory) {
    uint256 k = data.length / 2;
    bytes memory first = new bytes(k);
    bytes memory second = new bytes(data.length - k);
    assembly {
        mcopy(add(first,32), add(data,32), k)
        mcopy(add(second,32), add(add(data,32),k), sub(mload(data), k))
    }
    return (first,second);
}
"""
        self.assertFalse(
            any(
                n.get('nodeType') == 'InlineAssembly'
                for n in walk(lower_assembly(self.analyzed(sample)))
            )
        )
        for bad in (
            sample.replace('new bytes(k)', 'new bytes(k+1)'),
            sample.replace('sub(mload(data), k)', 'k'),
            sample.replace('add(second,32)', 'add(first,32)'),
        ):
            with self.assertRaises(Unsupported):
                lower_assembly(self.analyzed(bad))

    def test_constructor_return_requires_exact_prefix_and_length(self):
        sample = """
constructor(bytes memory data) {
    assembly {
        let length := mload(data)
        mstore8(add(data,31),0)
        return(add(data,31),add(length,1))
    }
}
"""
        self.assertTrue(
            any(
                n.get('name') == '#yul.returnPrefixedCode'
                for n in walk(lower_assembly(self.analyzed(sample)))
            )
        )
        for bad in (
            sample.replace('mstore8', 'mstore'),
            sample.replace('length,1', 'length,2'),
        ):
            with self.assertRaises(Unsupported):
                lower_assembly(self.analyzed(bad))

    def test_slot_binding_requires_a_local_storage_reference_and_word_slot(self):
        body = """
struct Cell { uint value; }
function ptr(bytes32 slot) internal pure returns (Cell storage r) {
    assembly { r.slot := slot }
}
"""
        ast = self.analyzed(body)
        self.assertTrue(
            any(n.get('name') == '#yul.slot' for n in walk(lower_assembly(ast)))
        )
        for field, bad in [('isOffset', True), ('valueSize', 2), ('suffix', 'offset')]:
            with self.subTest(field=field):
                changed = copy.deepcopy(ast)
                block = next(
                    n for n in walk(changed) if n.get('nodeType') == 'InlineAssembly'
                )
                dest = next(r for r in block['externalReferences'] if r['isSlot'])
                dest[field] = bad
                with self.assertRaises(Unsupported):
                    lower_assembly(changed)

    def test_reject_create_with_wrong_length_or_failure_copy(self):
        sample = """
function f(bytes memory b, bytes32 salt) public returns(address a) {
    assembly ("memory-safe") {
        a := create2(0,add(b,32),mload(b),salt)
        if iszero(a) {
            let size := returndatasize()
            let p := mload(0x40)
            returndatacopy(p,0,size)
            revert(p,size)
        }
    }
}
"""
        self.assertFalse(
            any(
                n.get('nodeType') == 'InlineAssembly'
                for n in walk(lower_assembly(self.analyzed(sample)))
            )
        )
        for changed in (
            sample.replace('add(b,32)', 'add(b,31)'),
            sample.replace('revert(p,size)', 'revert(p,32)'),
        ):
            with self.assertRaises(Unsupported):
                lower_assembly(self.analyzed(changed))

    def test_reject_rebinding_memory_with_alias_or_unbounded_count(self):
        sample = """
function f(uint n) public pure returns(bytes memory){
    bytes memory b = new bytes(n);
    uint count;
    for(uint i; i<n; ++i) { b[count++] = 0x11; }
    assembly { mstore(b,count) }
    return b;
}
"""
        self.assertFalse(
            any(
                n.get('nodeType') == 'InlineAssembly'
                for n in walk(lower_assembly(self.analyzed(sample)))
            )
        )
        for changed in (
            sample.replace(
                'uint count;', 'bytes memory shadow = b; uint count;'
            ).replace('return b;', 'return shadow;'),
            sample.replace('assembly {', 'count++; assembly {'),
        ):
            with self.assertRaises(Unsupported):
                lower_assembly(self.analyzed(changed))


class ProjectTests(unittest.TestCase):
    def check_models(self, cases, expectations):
        """Render each (namespace, source, contract) and evaluate its checked acceptance in Lean."""
        modules, evals = [], []
        for namespace, source, contract, mutate in cases:
            ast = compile_solc(compiler, {'P.sol': source}, {'*': {'': ['ast']}})['sources']['P.sol']['ast']
            model = importer.render_module(
                lower_assembly(project(ast, contract)), 'P.sol', contract,
                f'SolidCore.Solidity.{namespace}', True)
            modules.append(mutate(model))
            evals.append(f'#guard (match TypeCheck.CheckedInput.contract {namespace}.importedSourceUnit '
                         f'"{contract}" with | .ok _ => "ok" | .error e => reprStr e) == {expectations[namespace]}')
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / 'Scope.lean'
            script.write_text('import SolidCore.Solidity.Checked\n' + '\n'.join(modules)
                              + '\nopen SolidCore.Solidity\n' + '\n'.join(evals) + '\n')
            subprocess.run(['lake', 'env', 'lean', script], cwd=ROOT, check=True)

    def test_modifier_body_resolves_in_declaring_contract_scope(self):
        unrelated = "contract A { function pool() public view returns (uint) { return 1; } } "
        body = ("contract T { A a; function pool() public view returns (address) { return address(1); } "
                "modifier only() { require(msg.sender == pool(), 'x'); _; } "
                "function f() external only {} function g() external only {} }")
        private = ("contract B { function p() private pure returns (bool) { return true; } "
                   "modifier m() { require(p()); _; } } contract T is B { function f() external m {} }")
        same = lambda model: model
        # Only A declares `pool` after renaming T's own function: out of the body's scope.
        hidden = lambda model: model.replace('name := some "pool",\n    visibility := some Visibility.public_,\n'
                                             '    mutability := StateMutability.view,\n    params := [],\n'
                                             '    returns := [{ name := none, ty := Ty.address false',
                                             'name := some "poolRenamed",\n    visibility := some Visibility.public_,\n'
                                             '    mutability := StateMutability.view,\n    params := [],\n'
                                             '    returns := [{ name := none, ty := Ty.address false', 1)
        sample = 'pragma solidity 0.8.35; ' + unrelated + body
        rendered = importer.render_module(
            lower_assembly(project(compile_solc(compiler, {'P.sol': sample}, {'*': {'': ['ast']}})['sources']['P.sol']['ast'], 'T')),
            'P.sol', 'T', 'X', True)
        self.assertNotEqual(hidden(rendered), rendered)
        self.check_models([
            ('ScopeUnrelated', sample, 'T', same),
            ('ScopePrivate', 'pragma solidity 0.8.35; ' + private, 'T', same),
            ('ScopeHidden', sample, 'T', hidden),
        ], {'ScopeUnrelated': '"ok"', 'ScopePrivate': '"ok"',
            'ScopeHidden': '"SolidCore.Solidity.TypeCheck.TypeError.unknownFunction \\"pool\\""'})

    def test_external_contract_result_assigned_to_ancestor_type(self):
        source = """
pragma solidity 0.8.35;
interface I { function f() external view returns (uint); }
contract C is I { function f() external pure returns (uint) { return 7; } }
interface F { function get() external view returns (C); }
contract T {
    function assigned(F src) external view returns (I out) { out = src.get(); }
    function declared(F src) external view returns (uint) { I i = src.get(); return i.f(); }
}
"""
        self.check_models([('UpcastAssign', source, 'T', lambda model: model)], {'UpcastAssign': '"ok"'})

    def test_internal_call_captures_effectful_argument_with_stable_sibling(self):
        source = """
pragma solidity 0.8.35;
interface Host {
    function target() external view returns(Host);
    function clock() external view returns(uint);
    function schedule(uint) external returns(uint);
}
contract Probe {
    uint public count;
    Host private current;
    struct Delegates {Probe first;Probe second;}
    Delegates private delegates;
    uint private order;
    function step(uint n) external returns(uint){order=order*10+n;return order;}
    function sum(uint a,uint b,uint d) external pure returns(uint){return a+b+d;}
    function ordered() external returns(uint){delegates=Delegates(this,this);return this.sum(delegates.first.step(1),delegates.second.step(2),order);}
    function switchHost() external returns(uint){current=Host(address(7));return 9;}
    mapping(uint=>Host) private routes;
    function route(bool enabled,uint index) external returns(uint) {
        routes[1]=Host(address(this));
        if(enabled && routes[index].clock()==7)return 3;
        return 2;
    }
    function limited(uint n) internal pure returns(uint){require(n!=0,"zero");return n;}
    function looped(uint stop,uint v) external pure returns(uint n){
        while(n<stop && limited(v)*2>=v){n++;if(n%2==0)continue;}
    }
    function digest(bytes32 h) external pure returns(bytes32){return h;}
    function receiver() external view returns(Probe){return this;}
    function applyDigest(uint v) external view returns(bytes32){return this.receiver().digest(keccak256(abi.encode(v)));}
    function nested() external returns(uint){
        current=Host(address(this));
        return current.schedule(this.switchHost());
    }
    function credit(uint n,uint v) internal {count+=n+v;}
    function run(Host h,uint n) external returns(uint) {
        credit(n,h.target().schedule(h.clock()));return count;
    }
    function target() external view returns(Host){return Host(address(this));}
    function clock() external pure returns(uint){return 7;}
    function schedule(uint v) external returns(uint){count++;return v;}
    function when(Host h,uint48 t) external view returns(uint) {
        uint result=t==0?0:h.target().clock();return result;
    }
    function assigned(Host h,uint48 t) external view returns(uint result) {
        result=t==0?0:h.target().clock();
    }
}
"""
        ast = compile_solc(compiler, {'P.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['P.sol']['ast']
        model = importer.render_module(
            project(ast, 'Probe'),
            'P.sol',
            'Probe',
            'SolidCore.Solidity.StableArg',
            True,
        )
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / 'Stable.lean'
            p.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract StableArg.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  for (stop,x,want) in [(0,0,0),(3,7,3)] do
    match TypeCheck.CheckedContract.call 20000 c (.name "looped") Source.State.empty [.word stop,.word x] with
    | .ok (.returned _ [.word got]) => unless got == want do throw (IO.userError "wrong loop count")
    | r => throw (IO.userError (reprStr r))
  match TypeCheck.CheckedContract.call 20000 c (.name "looped") Source.State.empty [.word 1,.word 0] with
  | .ok (.reverted _ (.error "zero")) => pure ()
  | r => throw (IO.userError (reprStr r))
  match TypeCheck.CheckedContract.call 20000 c (.name "ordered") Source.State.empty [] with
  | .ok (.returned _ [.word 25]) => pure ()
  | r => throw (IO.userError (reprStr r))
  for (enabled,index,want) in [(0,9,2),(1,1,3)] do
    match TypeCheck.CheckedContract.call 20000 c (.name "route") Source.State.empty [.word enabled,.word index] with
    | .ok (.returned _ [.word got]) => unless got == want do throw (IO.userError "mapped receiver")
    | r => throw (IO.userError (reprStr r))
  match TypeCheck.CheckedContract.call 20000 c (.name "applyDigest") Source.State.empty [.word 17] with
  | .ok (.returned _ [v]) =>
    let want := Source.keccakWord (Source.wordToBytesBE 32 17)
    unless v.asStorageWord? == some want do throw (IO.userError s!"wrong digest {repr v}")
  | r => throw (IO.userError (reprStr r))
  match TypeCheck.CheckedContract.call 20000 c (.name "nested") Source.State.empty [] with
  | .ok (.returned _ [.word 9]) => pure ()
  | r => throw (IO.userError (reprStr r))
  for (host,t,want) in [(1,0,0),(0,1,7)] do
    for fn in ["when","assigned"] do
      match TypeCheck.CheckedContract.call 20000 c (.name fn) Source.State.empty [.word host,.word t] with
      | .ok (.returned _ [.word n]) => unless n == want do throw (IO.userError "wrong ternary initializer")
      | r => throw (IO.userError (reprStr r))
  match TypeCheck.CheckedContract.call 20000 c (.name "run") Source.State.empty [.word 0,.word 3] with
  | .ok (.returned _ [.word 11]) => pure ()
  | r => throw (IO.userError (reprStr r))
"""
            )
            subprocess.run(['lake', 'env', 'lean', '--run', p], cwd=ROOT, check=True)

    def test_sparse_return_from_nested_public_getter(self):
        source = """
pragma solidity 0.8.35;
contract Peer {}
contract Registry {
    struct Item {uint size;uint48 time;bool active;Peer target;uint248 parent;}
    mapping(uint=>Item) public items;
    function smallWord() external pure returns(uint248){return 19;}
    function entry() external view returns(Registry){return this;}
}
contract Probe is Registry {
    function run(Registry reg,uint248 id) external returns(uint,uint248) {
        items[id]=Item(17,8,true,Peer(address(42)),11);
        uint size;
        (size,,,,id)=reg.entry().items(id);
        return(size,id);
    }
    struct Pair {uint n;uint48 m;}
    function item() external pure returns(Pair memory,uint48){return (Pair(17,11),9);}
    function copyItem() external view returns(uint value){
        Pair memory q;
        (q,)=this.item();return q.n+q.m;
    }
    function declared(bool flag) external view returns(uint){
        (uint a,uint48 b)=flag?this.small():this.large();
        return a+b;
    }
    function small() external pure returns(uint,uint48) {return (4,2);}
    function large() external pure returns(uint,uint48) {return (8,3);}
    uint public stored;
    function choose(bool flag) external returns(uint,uint48) {
        uint48 other;
        (stored,other)=flag?this.small():this.large();
        return(stored,other);
    }
    function copyInto(Registry reg,uint248 id) external returns(uint,uint248) {
        items[id]=Item(17,8,true,Peer(address(42)),11);
        Item storage copy=items[id+1];
        (copy.size,,,,copy.parent)=reg.entry().items(id);
        copy.parent=reg.entry().smallWord();
        return(copy.size,copy.parent);
    }
}
"""
        ast = compile_solc(compiler, {'P.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['P.sol']['ast']
        model = importer.render_module(
            project(ast, 'Probe'),
            'P.sol',
            'Probe',
            'SolidCore.Solidity.MixedGetter',
            True,
        )
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / 'Getter.lean'
            p.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract MixedGetter.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  match TypeCheck.CheckedContract.call 10000 c (.name "copyItem") Source.State.empty [] with
  | .ok (.returned _ [.word 28]) => pure ()
  | r => throw (IO.userError (reprStr r))
  for (flag,a,b) in [(0,8,3),(1,4,2)] do
    match TypeCheck.CheckedContract.call 10000 c (.name "declared") Source.State.empty [.word flag] with
    | .ok (.returned _ [.word got]) => unless got == a+b do throw (IO.userError "wrong tuple initialization")
    | r => throw (IO.userError (reprStr r))
    match TypeCheck.CheckedContract.call 10000 c (.name "choose") Source.State.empty [.word flag] with
    | .ok (.returned _ [.word x,.word y]) => unless x == a && y == b do throw (IO.userError "wrong tuple branch")
    | r => throw (IO.userError (reprStr r))
  for (fn,want) in [("run",11),("copyInto",19)] do
    match TypeCheck.CheckedContract.call 10000 c (.name fn) Source.State.empty [.word 0,.word 5] with
    | .ok (.returned _ [.word 17,.word got]) => unless got == want do throw (IO.userError "wrong storage field")
    | r => throw (IO.userError (reprStr r))
"""
            )
            subprocess.run(['lake', 'env', 'lean', '--run', p], cwd=ROOT, check=True)

    def test_scalar_library_argument_order_and_memory_tuple_destinations(self):
        source = """
pragma solidity 0.8.35;
interface Feed {
    function quote(uint) external view returns(uint);
    function next() external view returns(Feed);
    function index() external view returns(uint);
    function fees(uint) external view returns(uint,uint);
}
library Bound {
    uint constant C=2;
    function min(uint a,uint b) internal pure returns(uint){return a<b?a:b;}
}
contract Probe {
    struct Reward {uint eth;uint rep;}
    function route(Feed f,uint used,uint rate) external view returns(uint) {
        return Bound.min(type(uint48).max-used,f.next().quote(f.index())*Bound.C/rate);
    }
    function exposure(Feed f,uint base) external view returns(uint,uint) {
        return (base+f.quote(1)*f.quote(2),f.index());
    }
    function index() external pure returns(uint){return 7;}
    function next() external view returns(Feed){return Feed(address(this));}
    function quote(uint i) external pure returns(uint){return i+8;}
    function fees(uint i) external pure returns(uint,uint){return(i+4,i+9);}
    function reward(Feed f,uint i) external view returns(uint,uint) {
        Reward memory r;
        (r.eth,r.rep)=f.fees(i);
        return(r.eth,r.rep);
    }
}
"""
        ast = compile_solc(compiler, {'P.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['P.sol']['ast']
        model = importer.render_module(
            lower_assembly(project(ast, 'Probe')),
            'P.sol',
            'Probe',
            'SolidCore.Solidity.ArgOrder',
            True,
        )
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / 'Args.lean'
            p.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract ArgOrder.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  let callFn := fun name args => TypeCheck.CheckedContract.call 8000 c (.name name) Source.State.empty args
  match callFn "exposure" [.word 0,.word 4] with
    | .ok (.returned _ [.word 94,.word 7]) => pure ()
    | r => throw (IO.userError (reprStr r))
  match callFn "reward" [.word 0,.word 10] with
    | .ok (.returned _ [.word 14,.word 19]) => pure ()
    | r => throw (IO.userError (reprStr r))
  for (used,rate) in [(0,3),(2^48-5,1),(0,0),(2^48,0)] do
    match callFn "route" [.word 0,.word used,.word rate] with
    | .ok (.returned _ [.word n]) =>
      unless (used == 0 && rate == 3 && n == 10) || (used == 2^48-5 && rate == 1 && n == 4) do
        throw (IO.userError "wrong arithmetic")
    | .ok (.reverted _ (.panic n)) =>
      unless rate == 0 && n == (if used == 0 then 18 else 17) do throw (IO.userError "wrong panic order")
    | r => throw (IO.userError (reprStr r))
"""
            )
            subprocess.run(['lake', 'env', 'lean', '--run', p], cwd=ROOT, check=True)

    def test_storage_struct_write_evaluates_value_before_mapping_key(self):
        source = """
pragma solidity 0.8.35;
interface Host { function quote(uint n) external view returns(uint); function token() external view returns(Host); }
library High {
    function max(uint a,uint b) internal pure returns(uint) { return a > b ? a : b; }
}
contract Probe {
    struct Price { uint amount; uint epoch; }
    struct Owner { Price price; uint other; }
    mapping(uint => Owner) private owners;
    function key(bool bad) internal pure returns(uint) {require(!bad,"key");return 9;}
    function arg(bool bad) internal pure returns(uint) {require(!bad,"value");return 6;}
    function quote(uint n) external pure returns(uint) {return n+1;}
    function token() external view returns(Host) {return Host(address(this));}
    function sumCheck(Host host,uint pledged,uint fees) external view returns(bool) {
        require(host.token().quote(6) >= pledged+fees,"unfunded");return true;
    }
    function run(Host host,bool badKey,bool badValue) external returns(uint,uint) {
        owners[key(badKey)].price = Price(High.max(host.quote(arg(badValue)),3),4);
        return (owners[9].price.amount,owners[9].price.epoch);
    }
}
"""
        ast = compile_solc(compiler, {'P.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['P.sol']['ast']
        model = importer.render_module(
            project(ast, 'Probe'),
            'P.sol',
            'Probe',
            'SolidCore.Solidity.WriteOrder',
            True,
        )
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / 'Order.lean'
            script.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract WriteOrder.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  for (pledged,fees) in [(3,4),(7,1),(2^256-1,1)] do
    let result := TypeCheck.CheckedContract.call 5000 c (.name "sumCheck") Source.State.empty [.word 0,.word pledged,.word fees]
    match result with
    | .ok (.returned _ [.word 1]) => unless pledged == 3 do throw (IO.userError "unexpected solvency")
    | .ok (.reverted _ (.error "unfunded")) => unless pledged == 7 do throw (IO.userError "wrong check failure")
    | .ok (.reverted _ (.panic 17)) => unless pledged == 2^256-1 do throw (IO.userError "wrong overflow")
    | _ => throw (IO.userError (reprStr result))
  for (k,v) in [(0,0),(0,1),(1,0),(1,1)] do
    let result := TypeCheck.CheckedContract.call 5000 c (.name "run") Source.State.empty [.word 0,.word k,.word v]
    match result with
    | .ok (.returned _ [.word 7,.word 4]) =>
        unless k == 0 && v == 0 do throw (IO.userError "expected a revert")
    | .ok (.reverted _ (.error reason)) =>
        unless (if v == 1 then reason == "value" else k == 1 && reason == "key") do
          throw (IO.userError s!"wrong assignment order {reason}")
    | _ => throw (IO.userError (reprStr result))
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', script], cwd=ROOT, check=True
            )

    def test_external_call_returns_struct_declared_in_receivers_base(self):
        source = """
pragma solidity 0.8.35;
contract Base { struct Item { uint n; } }
contract Ledger is Base {
    function read() external pure returns(Item memory i, uint extra) { i.n = 9; extra = 5; }
}
contract Reader {
    function read(Ledger ledger) external view returns(uint) {
        (Base.Item memory i, uint extra) = ledger.read();
        return i.n + extra;
    }
}
"""
        ast = compile_solc(compiler, {'Q.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['Q.sol']['ast']
        model = importer.render_module(
            project(ast, 'Reader'),
            'Q.sol',
            'Reader',
            'SolidCore.Solidity.InheritedReturn',
            True,
        )
        with tempfile.TemporaryDirectory() as directory:
            probe = Path(directory) / 'InheritedReturn.lean'
            probe.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  match TypeCheck.CheckedInput.contract InheritedReturn.importedSourceUnit "Reader" with
  | .ok _ => pure ()
  | .error e => throw (IO.userError (reprStr e))
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', probe], cwd=ROOT, check=True
            )

    def test_file_struct_shadowed_by_foreign_library_struct(self):
        source = """
pragma solidity 0.8.35;
struct Node {uint amount; bool live;}
library L { struct Node { address who; uint amount; } function value(Node memory n) internal pure returns(uint) {return n.amount;} }
contract Probe {
    mapping(uint=>Node) private slots;
    function run(uint x) external returns(uint,uint,bool) {
        slots[1] = Node(x,true);
        return (slots[1].amount, L.value(L.Node(address(9),x+5)), slots[1].live);
    }
}
"""
        ast = compile_solc(compiler, {'N.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['N.sol']['ast']
        model = importer.render_module(
            project(ast, 'Probe'),
            'N.sol',
            'Probe',
            'SolidCore.Solidity.SourceNode',
            True,
        )
        with tempfile.TemporaryDirectory() as tmp:
            probe = Path(tmp) / 'SourceNode.lean'
            probe.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract SourceNode.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  match TypeCheck.CheckedContract.call 10000 c (.name "run") Source.State.empty [.word 7] with
  | .ok (.returned _ [.word 7,.word 12,.word 1]) => pure ()
  | _ => throw (IO.userError "incorrect file or library struct field")
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', probe], cwd=ROOT, check=True
            )

    def test_distinct_library_store_types_use_their_own_fields(self):
        source = """
pragma solidity 0.8.35;
library A {
    struct Store { uint first; }
    function put(Store storage s, uint x) internal { s.first = x; }
}
library B {
    struct Store { uint pad; A.Store nested; }
    function write(Store storage s, uint x) internal { A.put(s.nested, x); }
}
contract Probe {
    B.Store private data;
    function run(uint x) public returns(uint, uint) {
        data.pad = 9;
        B.write(data, x);
        return (data.pad, data.nested.first);
    }
}
"""
        ast = compile_solc(compiler, {'D.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['D.sol']['ast']
        model = importer.render_module(
            project(ast, 'Probe'),
            'D.sol',
            'Probe',
            'SolidCore.Solidity.LayoutProbe',
            True,
        )
        with tempfile.TemporaryDirectory() as tmp:
            probe = Path(tmp) / 'LayoutProbe.lean'
            probe.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract LayoutProbe.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  match TypeCheck.CheckedContract.call 10000 c (.name "run") Source.State.empty [.word 123] with
  | .ok (.returned _ [.word pad, .word val]) =>
    unless pad == 9 && val == 123 do throw (IO.userError "incorrect library storage fields")
  | _ => throw (IO.userError "nested storage call failed")
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', probe], cwd=ROOT, check=True
            )

    def test_interface_result_preserves_inherited_external_methods(self):
        source = """
pragma solidity 0.8.35;
contract Base { function allowed() public pure returns(bool) { return true; } }
contract Game is Base {}
interface Pool { function game() external view returns(Game); }
contract Caller {
    function check(Pool pool) public view {
        require(pool.game().allowed(), "denied");
    }
}
"""
        ast = compile_solc(compiler, {'T.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['T.sol']['ast']
        projected = project(ast, 'Caller')
        game = next(node for node in projected['nodes'] if node.get('name') == 'Game')
        self.assertEqual(
            [b['baseName']['name'] for b in game['baseContracts']], ['Base']
        )

    def test_short_circuit_checks_the_right_view_only_when_needed(self):
        source = """
pragma solidity 0.8.35;
contract Probe {
    function positive(uint x) external pure returns(bool) { require(x != 0, 'zero'); return x == 1; }
    function check(bool skip, uint x) external view returns(uint) {
        if (!skip && this.positive(x)) return 11;
        require(skip || this.positive(x), 'negative');
        return 22;
    }
}
"""
        ast = compile_solc(compiler, {'C.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['C.sol']['ast']
        model = importer.render_module(
            project(ast, 'Probe'),
            'C.sol',
            'Probe',
            'SolidCore.Solidity.ShortCircuit',
            True,
        )
        with tempfile.TemporaryDirectory() as tmp:
            probe = Path(tmp) / 'Branch.lean'
            probe.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract ShortCircuit.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  for (skip,x,value,reason) in ([(1,0,22,""),(0,0,0,"zero"),(0,1,11,""),(0,2,0,"negative")] : List (Nat × Nat × Nat × String)) do
    match TypeCheck.CheckedContract.call 10000 c (.name "check") Source.State.empty [.word skip,.word x] with
    | .ok (.returned _ [.word n]) => unless reason.isEmpty && n == value do throw (IO.userError "incorrect branch")
    | .ok (.reverted _ err) =>
      let want := Source.ABI.Contract.encodeRevertData? c.core (.error reason)
      unless !reason.isEmpty && want.isSome && Source.ABI.Contract.encodeRevertData? c.core err == want do throw (IO.userError "wrong revert")
    | _ => throw (IO.userError "invalid short circuit execution")
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', probe], cwd=ROOT, check=True
            )

    def test_library_helper_closure_in_constructor_and_function_pointer(self):
        source = """
pragma solidity 0.8.35;
interface Service { function validate() external returns(bool); }
library Seed {
    function add(uint a) internal pure returns(uint) { return a+2; }
    function twice(uint a) internal pure returns(uint) { return Seed.add(a)*2; }
    function unused(Service s) internal { s.validate(); }
}
contract Base {
    uint internal initialized = Seed.twice(5);
    uint internal baseResult;
    constructor(uint x) { baseResult = Seed.add(x); }
}
contract Probe is Base {
    uint private fromModifier;
    function(uint) internal pure returns(uint) private saved;
    modifier stamp() { fromModifier = Seed.add(9); _; }
    constructor() Base(Seed.twice(3)) stamp { saved = callback; }
    function callback(uint a) internal pure returns(uint) { return Seed.add(a); }
    function read() external view returns(uint,uint,uint,uint) {
        return (initialized,baseResult,fromModifier,saved(7));
    }
}
"""
        ast = compile_solc(compiler, {'H.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['H.sol']['ast']
        # Import the complete library, including the unreferenced helper.
        model = importer.render_module(
            ast, 'H.sol', 'Probe', 'SolidCore.Solidity.HelperClosure', True
        )
        with tempfile.TemporaryDirectory() as tmp:
            probe = Path(tmp) / 'HelperClosure.lean'
            probe.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def names (c : TypeCheck.CheckedContract) : List String := c.core.table.map (·.name)
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract HelperClosure.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  -- The library as a root translates its own body, including the unreferenced
  -- helper and its external call; the consumer carries only the reachable closure.
  let seed ← match TypeCheck.CheckedInput.contract HelperClosure.importedSourceUnit "Seed" with
    | .ok seed => pure seed
    | .error e => throw (IO.userError s!"root library rejected: {reprStr e}")
  unless (names seed).any (·.startsWith "__internal_unused(") do
    throw (IO.userError s!"root library skipped its own body: {names seed}")
  unless (names c).any (·.startsWith "__internal___library_Seed_add(") &&
      (names c).any (·.startsWith "__internal___library_Seed_twice(") do
    throw (IO.userError s!"consumer is missing a reachable library helper: {names c}")
  if (names c).any (fun n => (n.splitOn "unused").length > 1) then
    throw (IO.userError s!"consumer imported an unreachable library helper: {names c}")
  let .ok (.returned st _) := TypeCheck.CheckedContract.construct 100000 c Source.State.empty [] | throw (IO.userError "constructor call failed")
  match TypeCheck.CheckedContract.call 100000 c (.name "read") st [] with
  | .ok (.returned _ [.word 14,.word 12,.word 11,.word 9]) => pure ()
  | other => throw (IO.userError s!"missing constructor or function pointer dependency {repr other}")
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', probe], cwd=ROOT, check=True
            )

        # The root check reads the unreferenced helper's body: an ill-typed body,
        # here a bool returned from a uint function, rejects the library.
        typed = source.replace(
            'function unused(Service s) internal { s.validate(); }',
            'function unused(uint a) internal pure returns(uint) { return a; }',
        )
        self.assertNotEqual(typed, source)
        ast = compile_solc(compiler, {'H.sol': typed}, {'*': {'': ['ast']}})[
            'sources'
        ]['H.sol']['ast']
        helper = next(
            f for f in walk(ast)
            if f.get('nodeType') == 'FunctionDefinition' and f.get('name') == 'unused'
        )
        ret = next(r for r in walk(helper['body']) if r.get('nodeType') == 'Return')
        ret['expression'] = {
            'id': ret['expression']['id'], 'src': ret['expression']['src'],
            'nodeType': 'Literal', 'kind': 'bool', 'value': 'true', 'hexValue': '74727565',
            'isConstant': True, 'isLValue': False, 'isPure': True, 'lValueRequested': False,
            'typeDescriptions': {'typeIdentifier': 't_bool', 'typeString': 'bool'},
        }
        model = importer.render_module(
            ast, 'H.sol', 'Probe', 'SolidCore.Solidity.HelperClosureInvalid', True
        )
        with tempfile.TemporaryDirectory() as tmp:
            probe = Path(tmp) / 'HelperClosureInvalid.lean'
            probe.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  match TypeCheck.CheckedInput.contract HelperClosureInvalid.importedSourceUnit "Seed" with
  | .error (.expectedType (.uint 256) .bool) => pure ()
  | .error e => throw (IO.userError s!"unexpected rejection {reprStr e}")
  | .ok _ => throw (IO.userError "root library accepted an ill-typed helper body")
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', probe], cwd=ROOT, check=True
            )

    def test_immutable_overriding_getter_keeps_constructor_and_runtime_binding(self):
        source = """
pragma solidity 0.8.35;
contract Token {}
interface I { function token() external view returns (Token); }
contract Probe is I {
    Token public immutable override token;
    constructor(Token initial) { token = initial; }
    function read() external view returns (Token) { return token; }
}
"""
        ast = compile_solc(compiler, {'I.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['I.sol']['ast']
        model = importer.render_module(
            project(ast, 'Probe'),
            'I.sol',
            'Probe',
            'SolidCore.Solidity.ImmutableOverride',
            True,
        )
        with tempfile.TemporaryDirectory() as tmp:
            probe = Path(tmp) / 'Override.lean'
            probe.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let .ok c := TypeCheck.CheckedInput.contract ImmutableOverride.importedSourceUnit "Probe" | throw (IO.userError "missing contract")
  let .ok (.returned st _) := TypeCheck.CheckedContract.construct 30000 c Source.State.empty [.word 8192] | throw (IO.userError "constructor failed")
  for method in ["token", "read"] do
    let .ok (.returned _ [.word 8192]) := TypeCheck.CheckedContract.call 30000 c (.name method) st [] | throw (IO.userError s!"incorrect immutable value in {method}")
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', probe], cwd=ROOT, check=True
            )

    def test_nested_constructor_receiver_and_mapping_receiver_arithmetic(self):
        source = """
pragma solidity 0.8.35;
interface Token { function amount() external view returns(uint); function approve(uint n) external returns(bool); }
interface Registry { function token() external view returns(Token); }
contract Probe {
    mapping(uint=>Token) accounts;
    constructor(Registry r) { r.token().approve(type(uint).max); }
    function configure(Token t) external { accounts[0] = t; }
    function run(uint extra) external { accounts[0].approve(accounts[0].amount() + extra); }
}
"""
        unit = compile_solc(
            compiler,
            {'P.sol': source},
            {'*': {'': ['ast'], 'Token': ['evm.methodIdentifiers']}},
        )
        selectors = unit['contracts']['P.sol']['Token']['evm']['methodIdentifiers']
        model = importer.render_module(
            project(unit['sources']['P.sol']['ast'], 'Probe'),
            'P.sol',
            'Probe',
            'SolidCore.Solidity.MappingReceiver',
            True,
        )
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / 'Mapped.lean'
            script.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract MappingReceiver.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  unless (c.program.constructorFunctionFor? c.decl).isSome do throw (IO.userError "missing constructor")
  let .ok (.returned st _) := TypeCheck.CheckedContract.call 30000 c (.name "configure") Source.State.empty [.word 8192] | throw (IO.userError "setup failed")
  let some tree := Source.ABI.Contract.callWithSelfDispatch 30000 c.core (.name "run") st [.word 8] | throw (IO.userError "missing method")
  let responder := Source.responderOfResults [
    {kind := .staticcall, target := 8192, calldata := """
                + str(list(bytes.fromhex(selectors['amount()'])))
                + """, success := true, output := Source.wordToBytesBE 32 4},
    {kind := .call, target := 8192, calldata := """
                + str(list(bytes.fromhex(selectors['approve(uint256)'])))
                + """ ++ Source.wordToBytesBE 32 12, success := true, output := Source.wordToBytesBE 32 1}] []
  let .ok (.returned _ _) := Source.SolI.runWith responder tree | throw (IO.userError "wrong receiver, argument or call order")
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', script], cwd=ROOT, check=True
            )

    def test_internal_call_with_storage_reference_view_and_checked_arithmetic(self):
        source = """
pragma solidity 0.8.35;
contract Ledger {}
interface Pool { function capitalLedger(uint248 source) external view returns (Ledger); }
contract Probe {
    struct Fork { uint backing; uint recovery; }
    mapping(uint248 => Fork) forks;
    function setup(uint248 source, uint backing, uint recovery) external {
        forks[source] = Fork(backing, recovery);
    }
    function read(uint248 source) external view returns (uint, uint) {
        return (forks[source].backing, forks[source].recovery);
    }
    function prepare(uint248 source, Pool pool) external {
        Fork storage fork = forks[source];
        prepareInternal(source, fork, pool.capitalLedger(source), fork.backing + fork.recovery);
    }
    function beforeCall(uint248 source, Pool pool) external {
        Fork storage fork = forks[source];
        prepareBefore(source, fork, fork.backing + fork.recovery, pool.capitalLedger(source));
    }
    function prepareInternal(uint248 source, Fork storage fork, Ledger ledger, uint amount) internal {
        fork.backing = amount;
        fork.recovery = uint160(address(ledger)) + source;
    }
    function prepareBefore(uint248 source, Fork storage fork, uint amount, Ledger ledger) internal {
        prepareInternal(source, fork, ledger, amount);
    }
}
"""
        result = compile_solc(
            compiler, {'P.sol': source},
            {'*': {'': ['ast'], 'Pool': ['evm.methodIdentifiers']}},
        )
        model = importer.render_module(
            project(result['sources']['P.sol']['ast'], 'Probe'),
            'P.sol', 'Probe', 'SolidCore.Solidity.StorageCallInputs', True,
        )
        selector = list(bytes.fromhex(
            result['contracts']['P.sol']['Pool']['evm']['methodIdentifiers']['capitalLedger(uint248)']
        ))
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / 'StorageCallInputs.lean'
            script.write_text(
                'import SolidCore.Solidity.Checked\n' + model + """
open SolidCore.Solidity
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract StorageCallInputs.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  let responder := Source.responderOfResults [
    {kind := .staticcall, target := 8192, calldata := """ + str(selector) + """
      ++ Source.wordToBytesBE 32 5, success := true, output := Source.wordToBytesBE 32 37}] []
  for entry in ["prepare", "beforeCall"] do
    let .ok (.returned st _) := TypeCheck.CheckedContract.call 30000 c (.name "setup") Source.State.empty [.word 5, .word 17, .word 19]
      | throw (IO.userError "setup failed")
    let some tree := Source.ABI.Contract.callWithSelfDispatch 30000 c.core (.name entry) st [.word 5, .word 8192]
      | throw (IO.userError "missing method")
    let .ok (.returned out _) := Source.SolI.runWith responder tree
      | throw (IO.userError "wrong call inputs")
    let .ok (.returned _ [.word backing, .word recovery]) := TypeCheck.CheckedContract.call 30000 c (.name "read") out [.word 5]
      | throw (IO.userError "missing storage result")
    unless backing == 36 && recovery == 42 do throw (IO.userError "storage alias or arithmetic changed")
    let .ok (.returned overflow _) := TypeCheck.CheckedContract.call 30000 c (.name "setup") Source.State.empty [.word 5, .word (2^256-1), .word 1]
      | throw (IO.userError "overflow setup failed")
    let some overflowTree := Source.ABI.Contract.callWithSelfDispatch 30000 c.core (.name entry) overflow [.word 5, .word 8192]
      | throw (IO.userError "missing overflow method")
    let .ok (.reverted _ (.panic code)) := Source.SolI.runWith (if entry == "beforeCall" then Source.responderOfResults [] [] else responder) overflowTree
      | throw (IO.userError "checked addition or evaluation order changed")
    unless code == 17 do throw (IO.userError "wrong panic")
    let rejected := Source.responderOfResults [
      {kind := .staticcall, target := 8192, calldata := """ + str(selector) + """
        ++ Source.wordToBytesBE 32 5, success := false, output := []}] []
    match Source.SolI.runWith rejected overflowTree with
    | .ok (.reverted _ (.empty)) =>
      unless entry == "prepare" do throw (IO.userError "external call moved before arithmetic")
    | .ok (.reverted _ (.panic 17)) =>
      unless entry == "beforeCall" do throw (IO.userError "arithmetic moved before external call")
    | _ => throw (IO.userError "wrong external failure")
"""
            )
            subprocess.run(['lake', 'env', 'lean', '--run', script], cwd=ROOT, check=True)

    def test_comparison_call_argument_evaluation_timing(self):
        source = """
pragma solidity 0.8.35;
interface Pool { function next() external view returns(uint); }
contract Probe {
    function read() internal pure returns(uint) { return 0; }
    function consume(bool b, uint y) internal pure returns(uint) { return b ? y : 9; }
    function reverse(uint y, bool b) internal pure returns(uint) { return consume(b, y); }
    function checked_(uint x, Pool pool) external view returns(uint) { return consume(read() != x+1, pool.next()); }
    function unchecked_(uint x, Pool pool) external view returns(uint) { unchecked { return consume(read() != x+1, pool.next()); } }
    function empty(uint x, Pool pool) external view returns(uint) { return consume(0 != x+1, pool.next()); }
    function emptyUnchecked(uint x, Pool pool) external view returns(uint) { unchecked { return consume(0 != x+1, pool.next()); } }
    function left(uint x, Pool pool) external view returns(uint) { return consume(x+1 != read(), pool.next()); }
    function earlier(uint x, Pool pool) external view returns(uint) { return reverse(pool.next(), read() != x+1); }
    function andSkip(uint x, Pool pool) external view returns(uint) { return consume(false && read() != x+1, pool.next()); }
    function orSkip(uint x, Pool pool) external view returns(uint) { return consume(true || read() != x+1, pool.next()); }
    function andRun(uint x, Pool pool) external view returns(uint) { return consume(true && read() != x+1, pool.next()); }
    function orRun(uint x, Pool pool) external view returns(uint) { return consume(false || read() != x+1, pool.next()); }
}
"""
        result = compile_solc(compiler, {'P.sol': source}, {'*': {'': ['ast'], '*': ['evm.methodIdentifiers']}})
        projected = project(result['sources']['P.sol']['ast'], 'Probe')
        checked = next(v for v in walk(projected) if v.get('nodeType') == 'FunctionDefinition' and v.get('name') == 'checked_')
        statements = checked['body']['statements'][0]['statements']
        self.assertEqual(statements[0]['initialValue']['expression']['name'], 'read')
        comparison = statements[1]
        self.assertEqual(comparison['declarations'][0]['typeName']['name'], 'bool')
        self.assertEqual(comparison['initialValue']['operator'], '!=')
        self.assertEqual(comparison['initialValue']['rightExpression']['operator'], '+')
        self.assertEqual(statements[2]['initialValue']['expression']['memberName'], 'next')
        model = importer.render_module(projected, 'P.sol', 'Probe', 'SolidCore.Solidity.ComparisonTiming', True)
        selector = list(bytes.fromhex(result['contracts']['P.sol']['Pool']['evm']['methodIdentifiers']['next()']))
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / 'ComparisonTiming.lean'
            script.write_text('import SolidCore.Solidity.Checked\n' + model + """
open SolidCore.Solidity
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract ComparisonTiming.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  let rejected := Source.responderOfResults [
    {kind := .staticcall, target := 8192, calldata := """ + str(selector) + """, success := false, output := []}] []
  let accepted := Source.responderOfResults [
    {kind := .staticcall, target := 8192, calldata := """ + str(selector) + """, success := true, output := Source.wordToBytesBE 32 7}] []
  for entry in ["checked_", "empty", "left", "andRun", "orRun", "unchecked_", "emptyUnchecked", "earlier", "andSkip", "orSkip"] do
    let some tree := Source.ABI.Contract.callWithSelfDispatch 30000 c.core (.name entry) Source.State.empty [.word (2^256-1), .word 8192]
      | throw (IO.userError ("missing method " ++ entry))
    let mustPanic := ["checked_", "empty", "left", "andRun", "orRun"].contains entry
    match Source.SolI.runWith rejected tree with
    | .ok (.reverted _ (.panic 17)) =>
      unless mustPanic do throw (IO.userError ("unexpected early panic " ++ entry))
    | .ok (.reverted _ (.empty)) =>
      if mustPanic then throw (IO.userError ("later external preceded comparison " ++ entry))
    | _ => throw (IO.userError ("wrong rejection " ++ entry))
    match Source.SolI.runWith accepted tree with
    | .ok (.reverted _ (.panic 17)) =>
      unless mustPanic || entry == "earlier" do throw (IO.userError ("unchecked or skipped panic " ++ entry))
    | .ok (.returned _ [.word value]) =>
      if mustPanic || entry == "earlier" then throw (IO.userError ("missing checked panic " ++ entry))
      unless value == (if entry == "orSkip" then 7 else 9) do throw (IO.userError ("wrong bool " ++ entry))
    | _ => throw (IO.userError ("wrong success " ++ entry))
""")
            subprocess.run(['lake', 'env', 'lean', '--run', script], cwd=ROOT, check=True)

    def test_comparison_argument_after_view_receiver_and_storage_library_read(self):
        source = """
pragma solidity 0.8.35;
interface Reporter { function createChild(uint248 source, uint outcome, bool fixed_) external returns(uint248); }
interface Pool { function reporters() external view returns(Reporter); }
library Tree {
    struct Store { mapping(uint64 => uint) values; }
    function get(Store storage self, uint64 root) internal view returns(uint) {return self.values[root];}
}
contract Probe {
    using Tree for Tree.Store;
    Tree.Store tree;
    struct Branch {uint64 root;}
    mapping(uint248 => Branch) branches;
    function setup(uint248 source, uint value) external {branches[source].root=3;tree.values[3]=value;}
    function run(uint248 source, Pool pool) external {
        pool.reporters().createChild(source, 2, tree.get(branches[source].root) != 0);
    }
}
"""
        result = compile_solc(
            compiler, {'P.sol': source},
            {'*': {'': ['ast'], '*': ['evm.methodIdentifiers']}},
        )
        model = importer.render_module(
            project(result['sources']['P.sol']['ast'], 'Probe'),
            'P.sol', 'Probe', 'SolidCore.Solidity.ComparisonInputs', True,
        )
        ids = result['contracts']['P.sol']
        receiver = list(bytes.fromhex(ids['Pool']['evm']['methodIdentifiers']['reporters()']))
        child = list(bytes.fromhex(ids['Reporter']['evm']['methodIdentifiers']['createChild(uint248,uint256,bool)']))
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / 'ComparisonInputs.lean'
            script.write_text('import SolidCore.Solidity.Checked\n' + model + """
open SolidCore.Solidity
set_option maxRecDepth 65536
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract ComparisonInputs.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  for value in [0, 7] do
    let .ok (.returned st _) := TypeCheck.CheckedContract.call 30000 c (.name "setup") Source.State.empty [.word 5, .word value]
      | throw (IO.userError "setup failed")
    let some tree := Source.ABI.Contract.callWithSelfDispatch 30000 c.core (.name "run") st [.word 5, .word 8192]
      | throw (IO.userError "missing method")
    let responder := Source.responderOfResults [
      {kind := .staticcall, target := 8192, calldata := """ + str(receiver) + """, success := true, output := Source.wordToBytesBE 32 4096},
      {kind := .call, target := 4096, calldata := """ + str(child) + """
        ++ Source.wordToBytesBE 32 5 ++ Source.wordToBytesBE 32 2 ++ Source.wordToBytesBE 32 (if value == 0 then 0 else 1),
        success := true, output := Source.wordToBytesBE 32 9}] []
    let .ok (.returned _ _) := Source.SolI.runWith responder tree
      | throw (IO.userError "wrong receiver, comparison, storage read or argument order")
""")
            subprocess.run(['lake', 'env', 'lean', '--run', script], cwd=ROOT, check=True)

    def test_paired_view_comparison_and_storage_field_argument(self):
        source = """
pragma solidity 0.8.35;
interface Oracle {function first() external view returns(uint);function second() external view returns(uint);function pay(uint fee,uint value) external returns(bool);}
contract Probe {
    struct Config {uint fee;}
    mapping(address => Config) config;
    function setup(address owner) external { config[owner].fee=17; }
    function right(Oracle o) private view returns(uint) {return o.second();}
    function run(Oracle o,address owner) external {
        require(o.first() > right(o), 'threshold');
        o.pay(config[owner].fee,o.second());
    }
}
"""
        result = compile_solc(
            compiler,
            {'P.sol': source},
            {'*': {'': ['ast'], 'Oracle': ['evm.methodIdentifiers']}},
        )
        ast = result['sources']['P.sol']['ast']
        ids = result['contracts']['P.sol']['Oracle']['evm']['methodIdentifiers']
        model = importer.render_module(
            project(ast, 'Probe'),
            'P.sol',
            'Probe',
            'SolidCore.Solidity.FieldInputs',
            True,
        )
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / 'Fields.lean'
            script.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract FieldInputs.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  let .ok (.returned st _) := TypeCheck.CheckedContract.call 30000 c (.name "setup") Source.State.empty [.word 5] | throw (IO.userError "setup failed")
  let some tree := Source.ABI.Contract.callWithSelfDispatch 30000 c.core (.name "run") st [.word 8192,.word 5] | throw (IO.userError "missing method")
  let first := """
                + str(list(bytes.fromhex(ids['first()'])))
                + """
  let second := """
                + str(list(bytes.fromhex(ids['second()'])))
                + """
  let pay := """
                + str(list(bytes.fromhex(ids['pay(uint256,uint256)'])))
                + """ ++ Source.wordToBytesBE 32 17 ++ Source.wordToBytesBE 32 9
  let .request (.external _ (.call q)) _ := tree | throw (IO.userError "missing left operand call")
  unless q.calldata == Source.bytesToByteArray first do throw (IO.userError "right operand was evaluated first")
  for lhs in [8,11] do
    let responder := Source.responderOfResults [
      {kind := .staticcall,target := 8192,calldata := first,success := true,output := Source.wordToBytesBE 32 lhs},
      {kind := .staticcall,target := 8192,calldata := second,success := true,output := Source.wordToBytesBE 32 9},
      {kind := .call,target := 8192,calldata := pay,success := true,output := Source.wordToBytesBE 32 1}] []
    match Source.SolI.runWith responder tree with
    | .ok (.returned _ _) => unless lhs == 11 do throw (IO.userError "ignored threshold")
    | .ok (.reverted _ (.error "threshold")) => unless lhs == 8 do throw (IO.userError "bad threshold order")
    | _ => throw (IO.userError "unexpected calldata or result")
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', script], cwd=ROOT, check=True
            )

    def test_struct_call_receiver_and_short_circuit_index_checks(self):
        source = """
pragma solidity 0.8.35;
interface Pair {function quote(uint quantity) external view returns(uint,uint);function token(uint side) external view returns(uint);}
contract Probe {
    struct Request {Pair pair; uint quantity;}
    function quote(Request memory r) external view returns(uint) {(uint amount,) = r.pair.quote(r.quantity);return amount;}
    function matches(Pair p,uint[] calldata ids,uint index) external view returns(bool) {
        require(ids[index] == p.token(0) || ids[index] == p.token(1), "id"); return true;
    }
}
"""
        result = compile_solc(
            compiler,
            {'P.sol': source},
            {'*': {'': ['ast'], 'Pair': ['evm.methodIdentifiers']}},
        )
        model = importer.render_module(
            project(result['sources']['P.sol']['ast'], 'Probe'),
            'P.sol',
            'Probe',
            'SolidCore.Solidity.ArrayGuard',
            True,
        )
        ids = result['contracts']['P.sol']['Pair']['evm']['methodIdentifiers']
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / 'Guard.lean'
            script.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract ArrayGuard.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  let quote := """
                + str(list(bytes.fromhex(ids['quote(uint256)'])))
                + """ ++ Source.wordToBytesBE 32 9
  let responder := Source.responderOfResults [{kind := .staticcall,target := 8192,calldata := quote,success := true,output := Source.wordToBytesBE 32 77 ++ Source.wordToBytesBE 32 11}] []
  let some tree := Source.ABI.Contract.callWithSelfDispatch 30000 c.core (.name "quote") Source.State.empty [.tuple [.word 8192,.word 9]] | throw (IO.userError "missing quote")
  let .ok (.returned _ [.word 77]) := Source.SolI.runWith responder tree | throw (IO.userError "wrong struct receiver or return")
  let selector := """
                + str(list(bytes.fromhex(ids['token(uint256)'])))
                + """
  for (xs,second) in ([([],false),([4],false),([8],true),([9],true)] : List (List Nat × Bool)) do
    let some tree := Source.ABI.Contract.callWithSelfDispatch 30000 c.core (.name "matches") Source.State.empty [.word 8192,.dynamicArray (xs.map Source.Value.word),.word 0] | throw (IO.userError "missing guard")
    let row := fun (side answer : Nat) => ({kind := .staticcall,target := 8192,calldata := selector ++ Source.wordToBytesBE 32 side,success := true,output := Source.wordToBytesBE 32 answer} : Source.LowLevelCallResult)
    let responder := Source.responderOfResults (if xs.isEmpty then [] else if second then [row 0 4,row 1 8] else [row 0 4]) []
    match Source.SolI.runWith responder tree with
    | .ok (.returned _ [.word 1]) => unless xs == [4] || xs == [8] do throw (IO.userError "unexpected match")
    | .ok (.reverted _ (.panic 50)) => unless xs.isEmpty do throw (IO.userError "unexpected bounds failure")
    | .ok (.reverted _ (.error "id")) => unless xs == [9] do throw (IO.userError "unexpected id failure")
    | _ => throw (IO.userError "wrong operand order or branch")
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', script], cwd=ROOT, check=True
            )

    def test_external_contract_result_assigned_to_ancestor(self):
        source = """
pragma solidity 0.8.35;
interface IToken { function price() external view returns(uint); }
contract Token is IToken { function price() external pure returns(uint){return 7;} }
interface Factory {function make(uint amount) external returns(Token);}
contract Probe {
    function run(Factory f) external returns(address) {IToken t = f.make(5); return address(t);}
}
"""
        compiled = compile_solc(
            compiler,
            {'P.sol': source},
            {'*': {'': ['ast'], 'Factory': ['evm.methodIdentifiers']}},
        )
        model = importer.render_module(
            project(compiled['sources']['P.sol']['ast'], 'Probe'),
            'P.sol',
            'Probe',
            'SolidCore.Solidity.AncestorResult',
            True,
        )
        selector = bytes.fromhex(
            compiled['contracts']['P.sol']['Factory']['evm']['methodIdentifiers'][
                'make(uint256)'
            ]
        )
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / 'Ancestor.lean'
            script.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract AncestorResult.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  let some tree := Source.ABI.Contract.callWithSelfDispatch 30000 c.core (.name "run") Source.State.empty [.word 8192] | throw (IO.userError "missing function")
  for (output,valid) in ([(Source.wordToBytesBE 32 123,true),([0],false),(Source.wordToBytesBE 32 (2^161+123),false)] : List (List Nat × Bool)) do
    let responder := Source.responderOfResults [{kind := .call,target := 8192,calldata := """
                + str(list(selector))
                + """ ++ Source.wordToBytesBE 32 5,success := true,output}] []
    match Source.SolI.runWith responder tree with
    | .ok (.returned _ [.word 123]) => unless valid do throw (IO.userError "accepted malformed contract address")
    | .ok (.reverted _ _) => if valid then throw (IO.userError "lost returned address")
    | _ => throw (IO.userError "bad call or conversion")
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', script], cwd=ROOT, check=True
            )

    def test_view_chain_evaluates_receiver_before_arguments(self):
        source = """
pragma solidity 0.8.35;
interface I {
    function child() external view returns(I);
    function index() external view returns(uint);
    function lookup(uint n) external view returns(I);
}
contract Probe is I {
    bool enabled;
    function child() external view returns(I) { require(enabled,'receiver'); return I(address(this)); }
    function index() external pure returns(uint) { revert('argument'); }
    function lookup(uint) external view returns(I) { return I(address(this)); }
    function run(I i, bool allow) external {
        enabled = allow;
        require(address(i.child().lookup(i.index())) == address(i), 'result');
    }
}
"""
        result = compile_solc(compiler, {'P.sol': source}, {'*': {'': ['ast']}})
        model = importer.render_module(
            project(result['sources']['P.sol']['ast'], 'Probe'),
            'P.sol',
            'Probe',
            'SolidCore.Solidity.EvaluationOrder',
            True,
        )
        with tempfile.TemporaryDirectory() as tmp:
            probe = Path(tmp) / 'Order.lean'
            probe.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract EvaluationOrder.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  for (allow,why) in ([(0,"receiver"),(1,"argument")] : List (Nat × String)) do
    match TypeCheck.CheckedContract.call 10000 c (.name "run") Source.State.empty [.word 0,.word allow] with
    | .ok (.reverted _ err) =>
      let got := Source.ABI.Contract.encodeRevertData? c.core err
      let want := Source.ABI.Contract.encodeRevertData? c.core (.error why)
      unless want.isSome && got == want do throw (IO.userError s!"unexpected revert {repr err}")
    | _ => throw (IO.userError "expected a failed nested call")
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', probe], cwd=ROOT, check=True
            )

    def test_view_call_chain_stays_inside_its_conditional_branch(self):
        source = """
pragma solidity 0.8.35;
interface Route { function child() external view returns(Route); function amount(uint x) external view returns(uint); }
contract Probe is Route {
    function child() external view returns(Route) { return Route(address(this)); }
    function amount(uint x) external pure returns(uint) { require(x>0, 'zero'); return x; }
    function read(Route route, bool skip, uint x) external view returns(uint) {
        if (skip) return 5;
        require(route.child().amount(x) != 0, 'missing');
        if (route.child().amount(x) > 1) return 7;
        return 9;
    }
}
"""
        result = compile_solc(compiler, {'T.sol': source}, {'*': {'': ['ast']}})
        model = importer.render_module(
            project(result['sources']['T.sol']['ast'], 'Probe'),
            'T.sol',
            'Probe',
            'SolidCore.Solidity.ViewChain',
            True,
        )
        with tempfile.TemporaryDirectory() as directory:
            probe = Path(directory) / 'Chain.lean'
            probe.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract ViewChain.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  for (skip,x,want) in ([(1,0,some 5),(0,0,none),(0,1,some 9),(0,2,some 7)] : List (Nat × Nat × Option Nat)) do
    match TypeCheck.CheckedContract.call 10000 c (.name "read") Source.State.empty [.word 0,.word skip,.word x], want with
    | .ok (.returned _ [.word a]), some b => unless a == b do throw (IO.userError "wrong view result")
    | .ok (.reverted _ _), none => pure ()
    | _,_ => throw (IO.userError s!"wrong branch for {skip},{x}")
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', probe], cwd=ROOT, check=True
            )

    def test_tuple_return_evaluates_only_its_selected_call(self):
        source = """pragma solidity 0.8.35;
contract Probe {
function inverse(uint n) internal pure returns(uint,uint) {return (12/n,1);}
function read(bool go,uint n) external pure returns(uint,uint) {return go ? inverse(n) : inverse(3);}
function narrowed(uint x) internal pure returns(uint48) {return uint48(x);}
function narrowBranch(bool skip, uint x) external pure returns(uint48) {return skip ? 0 : narrowed(x);}
}"""
        result = compile_solc(compiler, {'M.sol': source}, {'*': {'': ['ast']}})
        unit = project(result['sources']['M.sol']['ast'], 'Probe')
        model = importer.render_module(
            unit, 'M.sol', 'Probe', 'SolidCore.Solidity.TupleReturn', True
        )
        with tempfile.TemporaryDirectory() as directory:
            probe = Path(directory) / 'TupleReturn.lean'
            probe.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract TupleReturn.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  for (go,n,want) in ([(0,0,some 4),(1,2,some 6),(1,0,none)] : List (Nat × Nat × Option Nat)) do
    match TypeCheck.CheckedContract.callFunctionWithContext 10000 c "read" c.core.context Source.State.empty [.word go,.word n], want with
    | .ok (.returned _ [.word a,.word 1]), some e => unless a == e do throw (IO.userError "wrong tuple")
    | .ok (.reverted _ (.panic 18)), none => pure ()
    | _,_ => throw (IO.userError "wrong selected branch")
  for (skip,want) in ([(0,9),(1,0)] : List (Nat × Nat)) do
    match TypeCheck.CheckedContract.call 10000 c (.name "narrowBranch") Source.State.empty [.word skip,.word (2^48+9)] with
    | .ok (.returned _ [.word result]) => unless result == want do throw (IO.userError "wrong narrowed branch")
    | _ => throw (IO.userError "could not execute narrow return")
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', probe], cwd=ROOT, check=True
            )

    def test_view_selected_storage_alias_stays_bound_after_key_changes(self):
        source = """
pragma solidity 0.8.35;
contract Probe {
    struct Entry { uint v; }
    struct Owner { Entry account; }
    mapping(address => Owner) owners;
    address current;
    function selected() private view returns(address) { return current; }
    function run() external returns(uint,uint) {
        current = address(1);
        Entry storage e = owners[selected()].account;
        current = address(2);
        e.v = 11;
        return (owners[address(1)].account.v, owners[address(2)].account.v);
    }
}
"""
        ast = compile_solc(compiler, {'K.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['K.sol']['ast']
        model = importer.render_module(
            project(ast, 'Probe'),
            'K.sol',
            'Probe',
            'SolidCore.Solidity.BoundAlias',
            True,
        )
        with tempfile.TemporaryDirectory() as tmp:
            probe = Path(tmp) / 'Alias.lean'
            probe.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract BoundAlias.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  match TypeCheck.CheckedContract.call 10000 c (.name "run") Source.State.empty [] with
  | .ok (.returned _ [.word 11,.word 0]) => pure ()
  | _ => throw (IO.userError "the storage alias was rebound when its lookup key changed")
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', probe], cwd=ROOT, check=True
            )

    def test_nested_word_call_keeps_width_and_effectful_siblings_in_place(self):
        source = """
pragma solidity 0.8.35;
contract T {
    uint x;
    function inner(uint48 n) internal pure returns(uint48) { return n + 1; }
    function pair(uint a, uint b) internal pure returns(uint) { return a - b; }
    function read(uint48 n) external returns(uint,uint) {
        uint a = pair(n, inner(n));
        uint b = pair(++x, inner(n));
        return (a,b);
    }
}
"""
        ast = compile_solc(compiler, {'T.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['T.sol']['ast']
        unit = project(ast, 'T')
        fn = next(n for n in walk(unit) if n.get('name') == 'read')
        capture, first, second, _ = fn['body']['statements']
        local = capture['declarations'][0]
        self.assertEqual(local['typeName']['name'], 'uint48')
        self.assertEqual(capture['initialValue']['expression']['name'], 'inner')
        self.assertEqual(first['initialValue']['arguments'][1]['name'], local['name'])
        self.assertEqual(
            second['initialValue']['arguments'][1]['nodeType'], 'FunctionCall'
        )

    def test_fixed_array_argument_and_internal_view_are_evaluated_in_order(self):
        source = """
pragma solidity 0.8.35;
contract Probe {
    function cost() internal pure returns (uint) { return 7; }
    function calc(uint[3] calldata b, uint c) external pure returns (uint) {
        return b[0] + 10*b[1] + 100*b[2] + 1000*c;
    }
    function run(uint a,uint b,uint c) external view returns(uint out) {
        out = this.calc([a,b,c],cost());
    }
}
"""
        ast = compile_solc(compiler, {'A.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['A.sol']['ast']
        model = importer.render_module(
            project(ast, 'Probe'), 'A.sol', 'Probe', 'SolidCore.Solidity.FixedArg', True
        )
        with tempfile.TemporaryDirectory() as tmp:
            probe = Path(tmp) / 'Arg.lean'
            probe.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract FixedArg.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  match TypeCheck.CheckedContract.call 10000 c (.name "run") Source.State.empty [.word 1,.word 2,.word 3] with
  | .ok (.returned _ [.word 7321]) => pure ()
  | _ => throw (IO.userError "incorrect fixed-array argument or internal result")
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', probe], cwd=ROOT, check=True
            )

    def test_external_tuple_call_count_and_bytes_contents(self):
        source = """
pragma solidity 0.8.35;
contract Probe {
    struct Amount { uint value; }
    uint calls; uint x; uint y;
    function make() external returns(Amount memory) { ++calls; return Amount(calls + 3); }
    function record(Amount memory item) private { y = item.value; }
    function consume() external returns(uint,uint) { record(this.make()); return (y,calls); }
    function pair() external returns(uint,uint) { ++calls; return (11,31); }
    function observe() external returns(uint,uint,uint) { (x,y) = this.pair(); return (x,y,calls); }
    function sparse() external returns(uint,uint,uint) { (,y) = this.pair(); (x,) = this.pair(); return (x,y,calls); }
    function echo(bytes calldata b) external pure returns(bytes memory) { return b; }
    function empty() external view returns(bytes memory) { return this.echo(''); }
    function binary() external view returns(bytes memory) { return this.echo(hex'00ff01'); }
    function unicodeBytes() external view returns(bytes memory) { return this.echo(unicode'é'); }
}
"""
        result = compile_solc(compiler, {'T.sol': source}, {'*': {'': ['ast']}})
        model = importer.render_module(
            project(result['sources']['T.sol']['ast'], 'Probe'),
            'T.sol',
            'Probe',
            'SolidCore.Solidity.CallArguments',
            True,
        )
        with tempfile.TemporaryDirectory() as directory:
            probe = Path(directory) / 'CallArguments.lean'
            probe.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract CallArguments.importedSourceUnit "Probe" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  match TypeCheck.CheckedContract.call 10000 c (.name "observe") Source.State.empty [] with
  | .ok (.returned _ [.word 11,.word 31,.word 1]) => pure ()
  | _ => throw (IO.userError "wrong external result or call count")
  match TypeCheck.CheckedContract.call 10000 c (.name "consume") Source.State.empty [] with
  | .ok (.returned _ [.word 4,.word 1]) => pure ()
  | _ => throw (IO.userError "wrong result or call count for struct argument")
  match TypeCheck.CheckedContract.call 10000 c (.name "sparse") Source.State.empty [] with
  | .ok (.returned _ [.word 11,.word 31,.word 2]) => pure ()
  | _ => throw (IO.userError "wrong omitted tuple slot or call count")
  for (name,want) in ([("empty",[]),("binary",[0,255,1]),("unicodeBytes",[195,169])] : List (String × List Nat)) do
    match TypeCheck.CheckedContract.call 10000 c (.name name) Source.State.empty [] with
    | .ok (.returned _ [.bytes actual]) => unless actual == want do throw (IO.userError s!"wrong bytes in {name}")
    | _ => throw (IO.userError s!"failed byte call {name}")
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', probe], cwd=ROOT, check=True
            )

    def test_external_tuple_assignment_captures_one_call(self):
        source = """
pragma solidity 0.8.35;
interface Pair { function read() external returns(uint256,uint256); }
contract Reader {
    uint256 x;
    uint256 y;
    function observe(Pair p) external { (x,y) = p.read(); }
    function repeated(Pair p) external { (x,x) = p.read(); }
}
"""
        ast = compile_solc(compiler, {'T.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['T.sol']['ast']
        selected = project(ast, 'Reader')
        functions = {
            n['name']: n['body']['statements'][0]
            for n in walk(selected)
            if n.get('nodeType') == 'FunctionDefinition' and n.get('body')
        }
        capture, second, first = functions['observe']['statements']
        self.assertEqual(capture['initialValue']['expression']['memberName'], 'read')
        temps = [decl['name'] for decl in capture['declarations']]
        self.assertEqual(
            [
                (
                    st['expression']['leftHandSide']['name'],
                    st['expression']['rightHandSide']['name'],
                )
                for st in (second, first)
            ],
            [('y', temps[1]), ('x', temps[0])],
        )
        self.assertEqual(functions['repeated']['nodeType'], 'ExpressionStatement')
        self.assertEqual(
            sum(
                n.get('nodeType') == 'FunctionCall' for n in walk(functions['observe'])
            ),
            1,
        )

    def test_type_namespace_with_inherited_obligations(self):
        source = """
pragma solidity 0.8.35;
interface Base { function value() external view returns(uint); }
contract Owner is Base { struct Item { uint n; } uint public value; }
contract Reader {
    function read(Owner.Item memory item) external pure returns(uint) { return item.n; }
}
"""
        ast = compile_solc(compiler, {'T.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['T.sol']['ast']
        projected = project(ast, 'Reader')
        owner = next(n for n in projected['nodes'] if n.get('name') == 'Owner')
        self.assertTrue(owner['abstract'])
        self.assertEqual([member['name'] for member in owner['nodes']], ['Item'])
        original = next(n for n in ast['nodes'] if n.get('name') == 'Owner')
        self.assertEqual(
            next(n for n in project(ast, 'Owner')['nodes'] if n.get('name') == 'Owner'),
            original,
        )

    def test_public_mapping_getter_returns_struct_fields_and_omits_arrays(self):
        source = """
pragma solidity 0.8.35;
contract Book { struct Item { uint256 x; address y; uint[] hidden; } mapping(uint=>Item) public items; }
contract View { function fields(Book b, uint i) external view returns(uint256,address) { return b.items(i); } }
"""
        result = compile_solc(
            compiler, {'Book.sol': source}, {'*': {'': ['ast'], 'Book': ['abi']}}
        )
        getter = next(
            fn
            for fn in result['contracts']['Book.sol']['Book']['abi']
            if fn.get('name') == 'items'
        )
        self.assertEqual(
            [(arg['name'], arg['type']) for arg in getter['outputs']],
            [('x', 'uint256'), ('y', 'address')],
        )
        model = importer.render_module(
            project(result['sources']['Book.sol']['ast'], 'View'),
            'Book.sol',
            'View',
            'SolidCore.Solidity.GetterProbe',
            True,
        )
        with tempfile.TemporaryDirectory() as directory:
            probe = Path(directory) / 'Getter.lean'
            probe.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  match TypeCheck.CheckedInput.contract GetterProbe.importedSourceUnit "View" with
  | .ok _ => pure ()
  | .error e => throw (IO.userError (reprStr e))
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', probe], cwd=ROOT, check=True
            )

    def test_override_resolves_struct_in_declaring_bases_ancestry(self):
        source = """
pragma solidity 0.8.35;
abstract contract A { struct Item { uint value; } }
abstract contract B is A { function inspect(Item memory x) internal pure virtual returns(uint); }
contract C is B {
    function inspect(Item memory x) internal pure override returns(uint) { return x.value; }
    function read(uint n) external pure returns(uint) { return inspect(Item(n)); }
}
"""
        ast = compile_solc(compiler, {'O.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['O.sol']['ast']
        model = importer.render_module(
            project(ast, 'C'), 'O.sol', 'C', 'SolidCore.Solidity.OverrideProbe', True
        )
        with tempfile.TemporaryDirectory() as directory:
            probe = Path(directory) / 'Override.lean'
            probe.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract OverrideProbe.importedSourceUnit "C" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  match TypeCheck.CheckedContract.callFunctionWithContext 5000 c "read" Source.Context.empty Source.State.empty [.word 12345] with
  | .ok (.returned _ [.word 12345]) => pure ()
  | _ => throw (IO.userError "inherited struct override execution failed")
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', probe], cwd=ROOT, check=True
            )

    def test_conditional_external_return_evaluates_only_the_selected_branch(self):
        source = """
pragma solidity 0.8.35;
interface I { function get() external view returns(uint); }
contract T {
    function read(bool skip, I target) public view returns(uint) {
        return skip ? 0 : target.get();
    }
}
"""
        src = compile_solc(compiler, {'T.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['T.sol']['ast']
        original = next(n for n in walk(src) if n.get('nodeType') == 'Conditional')
        rewritten = next(
            n for n in walk(project(src, 'T')) if n.get('nodeType') == 'IfStatement'
        )
        self.assertEqual(rewritten['condition'], original['condition'])
        for branch, arm in [
            ('trueBody', 'trueExpression'),
            ('falseBody', 'falseExpression'),
        ]:
            self.assertEqual(rewritten[branch]['expression'], original[arm])
            self.assertEqual(rewritten[branch]['nodeType'], 'Return')

    def test_static_encode_call_uses_resolved_selector_and_preserves_conversions(self):
        source = """
pragma solidity 0.8.35;
interface I { function send(address a, uint n) external; }
contract T {
    function simple(I i, address a, uint n) external pure returns(bytes memory) {return abi.encodeCall(i.send,(a,n));}
    function identity(I i) internal pure returns(I) {return i;}
    function pack(I i, address a, uint n) public pure returns(bytes memory,bytes memory,bytes memory,bytes memory) {
        return (abi.encodeCall(I.send,(a,n)), abi.encodeCall(I.send,(a,1)), abi.encodeCall(i.send,(a,n)), abi.encodeCall(identity(i).send,(a,n)));
    }
}
"""
        ast = compile_solc(compiler, {'Test.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['Test.sol']['ast']
        selected = project(ast, 'T')
        calls = [
            n
            for n in walk(selected)
            if n.get('memberName') in ('encodeCall', 'encodeWithSelector')
        ]
        self.assertEqual(
            [n['memberName'] for n in calls],
            [
                'encodeWithSelector',
                'encodeWithSelector',
                'encodeCall',
                'encodeWithSelector',
                'encodeCall',
            ],
        )
        selector = next(
            n['functionSelector']
            for n in walk(ast)
            if n.get('nodeType') == 'FunctionDefinition' and n.get('name') == 'send'
        )
        self.assertTrue(any(n.get('value') == '0x' + selector for n in walk(selected)))
        self.assertFalse(
            any(n.get('memberName') == 'encodeWithSelector' for n in walk(ast))
        )

        one = source[: source.index('    function identity')] + '}'
        ast = compile_solc(compiler, {'T.sol': one}, {'*': {'': ['ast']}})['sources'][
            'T.sol'
        ]['ast']
        model = importer.render_module(
            project(ast, 'T'), 'T.sol', 'T', 'SolidCore.Solidity.EncodeBound', True
        )
        expected = (
            bytes.fromhex(selector)
            + (231).to_bytes(32, 'big')
            + (54321).to_bytes(32, 'big')
        )
        with tempfile.TemporaryDirectory() as tmp:
            probe = Path(tmp) / 'EncodeBound.lean'
            probe.write_text(
                'import SolidCore.Solidity.Checked\n'
                + model
                + """
open SolidCore.Solidity
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract EncodeBound.importedSourceUnit "T" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  for token in ([0,42,2^159] : List Nat) do
    match TypeCheck.CheckedContract.call 10000 c (.name "simple") Source.State.empty [.word token,.word 231,.word 54321] with
    | .ok (.returned _ [.bytes encoded]) => unless encoded == """
                + str(list(expected))
                + """ do throw (IO.userError "wrong bound selector or arguments")
    | _ => throw (IO.userError "could not encode bound function")
"""
            )
            subprocess.run(
                ['lake', 'env', 'lean', '--run', probe], cwd=ROOT, check=True
            )

    def test_interfaces_keep_bases_and_structs_but_only_need_parameter_contract_names(
        self,
    ):
        source = """
pragma solidity 0.8.35;
contract Foreign { function live() public {} }
contract Param { function unrelated() external {} }
contract Types { struct Entry { Foreign target; uint amount; } }
interface Base { function inherited(Types.Entry memory e) external; }
interface Target is Base { function pass(Param a) external returns(Param); }
contract Caller { function run(Foreign f) external { f.live(); } }
contract ExternalCaller { function inheritedOnly(Target t) external pure returns (Target) { return t; } }
"""
        ast = compile_solc(compiler, {'T.sol': source}, {'*': {'': ['ast']}})[
            'sources'
        ]['T.sol']['ast']

        def by_name(unit):
            return {
                n['name']: n
                for n in unit['nodes']
                if n.get('nodeType') == 'ContractDefinition'
            }

        actual = by_name(project(ast, 'Target'))
        original = by_name(ast)
        self.assertEqual(actual['Target'], original['Target'])
        self.assertEqual(actual['Base'], original['Base'])
        self.assertEqual(actual['Types']['nodes'], original['Types']['nodes'])
        self.assertEqual(actual['Foreign']['nodes'], [])
        external = by_name(project(ast, 'ExternalCaller'))
        self.assertEqual(external['Target'], original['Target'])
        self.assertEqual(external['Param']['nodes'], [])
        self.assertEqual(external['Foreign'], original['Foreign'])
        self.assertEqual(
            by_name(project(ast, 'Caller'))['Foreign'], original['Foreign']
        )

    def test_type_only_and_executable_contract_dependencies(self):
        ast = compile_solc(
            compiler,
            {
                'Project.sol': """
pragma solidity 0.8.35;
contract Foreign {
    struct S { uint a; }
    function m() external pure returns(uint) { return 1; }
}
contract TypeOnly { function read(Foreign.S memory s) public pure returns(uint) { return s.a; } }
contract Caller { function read(Foreign f) public view returns(uint) { return f.m(); } }
"""
            },
            {'*': {'': ['ast']}},
        )['sources']['Project.sol']['ast']

        def members(target):
            declaration = next(
                d for d in project(ast, target)['nodes'] if d.get('name') == 'Foreign'
            )
            return [d.get('name') for d in declaration['nodes']]

        self.assertEqual(members('TypeOnly'), ['S'])
        self.assertEqual(members('Caller'), ['S', 'm'])
        self.assertEqual(members('Foreign'), ['S', 'm'])



class ZoltarAssemblyTests(unittest.TestCase):
    """The inline assembly in Zoltar's contracts: exact rewrites, and two blocks
    kept as native `Stmt.inlineYul` because they read EVM frame state."""

    def lowered(self, source, contract):
        ast = compile_solc(compiler, {'Z.sol': source}, {'*': {'': ['ast']}})['sources']['Z.sol']['ast']
        return lower_assembly(project(ast, contract))

    @staticmethod
    def synthetic_ids(ast):
        # As Zoltar's check_contracts.py does before rendering: lowering
        # temporaries get ids above every solc id; they are referenced by name.
        nodes = [v for v in walk(ast) if isinstance(v, dict)]
        fresh = max((v['id'] for v in nodes if isinstance(v.get('id'), int)), default=0)
        for v in nodes:
            if v.get('nodeType') == 'VariableDeclaration' and 'id' not in v:
                fresh += 1
                v['id'] = fresh
        return ast

    def module(self, source, contract, namespace):
        lowered = self.synthetic_ids(self.lowered(source, contract))
        kept = [b for b in walk(lowered) if b.get('nodeType') == 'InlineAssembly']
        return kept, importer.render_module(lowered, 'Z.sol', contract, namespace, True)

    def run_lean(self, name, text):
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp) / f'{name}.lean'
            script.write_text(text)
            subprocess.run(['lake', 'env', 'lean', '--run', script], cwd=ROOT, check=True)

    LABEL = """
pragma solidity 0.8.35;
contract Labels {
    function touch(bytes memory b) internal pure returns (uint256) { return b.length; }
    function labelHash(bytes memory label) public pure returns (bytes32 reserved, bytes32 full, uint256 header) {
        bytes memory withoutSpaces = new bytes(label.length);
        uint256 withoutSpacesLength;
        for (uint256 i; i < label.length; i++) {
            uint8 character = uint8(label[i]);
            require(character >= 0x20 && character <= 0x7e, 'printable');
            if (character >= 65 && character <= 90) label[i] = bytes1(character + 32);
            if (character != 0x20) withoutSpaces[withoutSpacesLength++] = label[i];
        }
        BEFORE
        assembly ('memory-safe') {
            mstore(withoutSpaces, withoutSpacesLength)
        }
        return (keccak256(withoutSpaces), keccak256(label), withoutSpaces.length);
    }
}
"""

    def test_label_length_header_truncation_with_inert_calls(self):
        # ZoltarQuestionData._validatedOutcomeLabelHash: conversions and
        # `require` between the allocation and the header write cannot reach
        # the fresh buffer, so the exact compaction applies.
        kept, model = self.module(self.LABEL.replace('BEFORE', ''), 'Labels', 'SolidCore.Solidity.ZoltarLabels')
        self.assertEqual(kept, [])
        self.run_lean('ZoltarLabels', 'import SolidCore.Solidity.Checked\n' + model + """
open SolidCore.Solidity
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
def check (input lowered compact : List Nat) : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract ZoltarLabels.importedSourceUnit "Labels" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  match TypeCheck.CheckedContract.call 30000 c (.name "labelHash") Source.State.empty [.bytes input] with
  | .ok (.returned _ [.word reserved, .word full, .word header]) =>
    unless header == compact.length do throw (IO.userError s!"length header {header}")
    unless reserved == Source.keccakWord compact do throw (IO.userError "hash of the truncated buffer")
    unless full == Source.keccakWord lowered do throw (IO.userError "hash of the lowered label")
  | .ok (.reverted _ err) => throw (IO.userError s!"reverted {reprStr err}")
  | _ => throw (IO.userError "unexpected outcome")
def main : IO Unit := do
  check [0x41, 0x62, 0x20, 0x43] [0x61, 0x62, 0x20, 0x63] [0x61, 0x62, 0x63]
  check [0x58, 0x59] [0x78, 0x79] [0x78, 0x79]
  check [] [] []
  check [0x20, 0x20, 0x41] [0x20, 0x20, 0x61] [0x61]
""")
        # An alias or a call that receives the buffer keeps the original rejection.
        for before in ('bytes memory shadow = withoutSpaces;', 'touch(withoutSpaces);'):
            with self.subTest(before=before), self.assertRaisesRegex(
                Unsupported, r'assembly outer binding withoutSpaces \(bytes\)'
            ):
                self.lowered(self.LABEL.replace('BEFORE', before), 'Labels')

    PAGE = """
pragma solidity 0.8.35;
contract Pages {
    struct Leaf { uint256 id; uint256 amount; }
    function page(uint256[] memory ids, uint256 limit) public pure returns (Leaf[] memory leaves) {
        leaves = new Leaf[](limit);
        uint256 writeIndex = 0;
        for (uint256 i = 0; i < ids.length && i < limit; i++) {
            if (ids[i] % 2 == 1) {
                leaves[writeIndex] = Leaf({id: ids[i], amount: ids[i] * 10});
                writeIndex += 1;
            }
        }
        EXTRA
        assembly ('memory-safe') {
            mstore(leaves, writeIndex)
        }
    }
}
"""

    def test_struct_array_truncation_by_guarded_counter(self):
        # EscalationGameCarry.getCarryLeafPageByOutcome: each `count += 1`
        # directly follows an in-bounds write at `count`, so count <= capacity.
        kept, model = self.module(self.PAGE.replace('EXTRA', ''), 'Pages', 'SolidCore.Solidity.ZoltarPages')
        self.assertEqual(kept, [])
        self.run_lean('ZoltarPages', 'import SolidCore.Solidity.Checked\n' + model + """
open SolidCore.Solidity
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract ZoltarPages.importedSourceUnit "Pages" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  for (ids, limit, expected) in [([1, 2, 3, 5], 4, [1, 3, 5]), ([2, 4], 3, []), ([7, 9], 2, [7, 9]), ([1, 3, 5], 2, [1, 3]), ([1, 3, 5], 0, [])] do
    match TypeCheck.CheckedContract.call 30000 c (.name "page") Source.State.empty
        [.dynamicArray (ids.map .word), .word limit] with
    | .ok (.returned _ [.dynamicArray leaves]) =>
      let decoded := leaves.filterMap fun
        | .tuple [.word id, .word amount] => if amount == id * 10 then some id else none
        | _ => none
      unless decoded == expected && leaves.length == expected.length do
        throw (IO.userError s!"page {ids} {limit}: {decoded}")
    | .ok (.reverted _ err) => throw (IO.userError s!"reverted {reprStr err}")
    | _ => throw (IO.userError "unexpected outcome")
""")
        # Other uses of the array or the counter keep the original rejection.
        for extra in ('writeIndex += 1;', 'leaves[0] = Leaf({id: 1, amount: 1});', 'Leaf[] memory shadow = leaves;'):
            with self.subTest(extra=extra), self.assertRaisesRegex(Unsupported, r'assembly outer binding leaves'):
                self.lowered(self.PAGE.replace('EXTRA', extra), 'Pages')

    DEPLOY = """
pragma solidity 0.8.35;
contract Deployer {
    function deploy(bytes memory initCode) public returns (address deployed) {
        assembly ('memory-safe') {
            deployed := create(0, add(initCode, 0x20), mload(initCode))
        }
        _touch();
        _check(deployed);
    }
    function _touch() private pure {}
    function _check(address deployed) private pure { _requireDeployed(deployed); }
    function _requireDeployed(address deployed) private pure {
        if (deployed != address(0)) return;
        assembly ('memory-safe') {
            let size := returndatasize()
            if gt(size, 0) {
                let data := mload(0x40)
                returndatacopy(data, 0, size)
                revert(data, SIZE)
            }
        }
        revert('Contract deployment failed');
    }
}
"""

    def test_returndata_bubble_survives_internal_helpers(self):
        # CreationCodeStorage._requireDeployed reads the returndata of a CREATE
        # made by its caller; the block stays native and internal calls keep it.
        kept, model = self.module(self.DEPLOY.replace('SIZE', 'size'), 'Deployer', 'SolidCore.Solidity.ZoltarDeployer')
        self.assertEqual(len(kept), 1)
        self.assertEqual(kept[0]['externalReferences'], [])
        self.assertIn('.returndataCopy (.read (.local "data")) (.literal 0) (.read (.local "size"))', model)
        self.run_lean('ZoltarDeployer', 'import SolidCore.Solidity.Checked\n' + model + """
open SolidCore.Solidity
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract ZoltarDeployer.importedSourceUnit "Deployer" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  let initCode : List Source.Byte := [0x60, 0x00, 0x60, 0x00]
  for (success, output) in [(true, []), (false, [0xde, 0xad, 0xbe, 0xef]), (false, [])] do
    let responder := Source.responderOfResults [] [
      { contractName := "#yul.create", constructorArgs := initCode, value := 0, salt? := none,
        success, address := if success then 0xbeef else 0, output }]
    let some tree := Source.ABI.Contract.callWithSelfDispatch 30000 c.core (.name "deploy")
        Source.State.empty [.bytes initCode]
      | throw (IO.userError "missing method")
    match success, output, Source.SolI.runWith responder tree with
    | true, _, .ok (.returned _ [.word 0xbeef]) => pure ()
    | false, [], .ok (.reverted _ (.error "Contract deployment failed")) => pure ()
    | false, _ :: _, .ok (.reverted _ (.raw bytes)) =>
      unless bytes == output do throw (IO.userError "returndata changed across internal helpers")
    | _, _, .ok (.reverted _ err) => throw (IO.userError s!"unexpected revert {reprStr err}")
    | _, _, .ok (.returned _ values) => throw (IO.userError s!"unexpected return of {values.length} values")
    | _, _, _ => throw (IO.userError "unexpected outcome")
""")
        # A near miss keeps the original rejection.
        with self.assertRaisesRegex(Unsupported, r'assembly builtin returndatasize'):
            self.lowered(self.DEPLOY.replace('SIZE', '1'), 'Deployer')

    OPTIONAL = """
pragma solidity 0.8.35;
interface IERC20 { function transfer(address to, uint256 value) external returns (bool); }
contract Optional {
    // A storage array leaves the frame's scratch word unproven for the source
    // rewrites, as in Zoltar's token-holding contracts.
    uint256[] private history;
    error SafeERC20FailedOperation(address token);
    function send(IERC20 token) public {
        _callOptionalReturn(token, abi.encodeCall(token.transfer, (address(7), 9)));
        _callOptionalReturn(token, abi.encodeCall(token.transfer, (address(7), 10)));
    }
    function _callOptionalReturn(IERC20 token, bytes memory data) private {
        uint256 returnSize;
        uint256 returnValue;
        assembly ('memory-safe') {
            let success := call(gas(), token, 0, add(data, 0x20), mload(data), 0, 0x20)
            if iszero(success) {
                let ptr := mload(0x40)
                returndatacopy(ptr, 0, returndatasize())
                revert(ptr, returndatasize())
            }
            returnSize := returndatasize()
            returnValue := mload(OFFSET)
        }
        if (returnSize == 0 ? address(token).code.length == 0 : returnValue != 1) {
            revert SafeERC20FailedOperation(address(token));
        }
    }
}
"""

    def test_optional_return_call_reads_partly_overwritten_scratch(self):
        # OpenZeppelin SafeERC20._callOptionalReturn: CALL writes only the
        # returned bytes over the scratch word that `mload(0)` then reads.
        result = compile_solc(compiler, {'Z.sol': self.OPTIONAL.replace('OFFSET', '0')},
                              {'*': {'': ['ast'], 'IERC20': ['evm.methodIdentifiers']}})
        selector = list(bytes.fromhex(
            result['contracts']['Z.sol']['IERC20']['evm']['methodIdentifiers']['transfer(address,uint256)']))
        kept, model = self.module(self.OPTIONAL.replace('OFFSET', '0'), 'Optional', 'SolidCore.Solidity.ZoltarOptional')
        self.assertEqual(len(kept), 1)
        self.run_lean('ZoltarOptional', 'import SolidCore.Solidity.Checked\n' + model + """
open SolidCore.Solidity
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
def main : IO Unit := do
  let c ← match TypeCheck.CheckedInput.contract ZoltarOptional.importedSourceUnit "Optional" with
    | .ok c => pure c
    | .error e => throw (IO.userError (reprStr e))
  let transfer (value : Nat) := """ + str(selector) + """ ++ Source.wordToBytesBE 32 7 ++ Source.wordToBytesBE 32 value
  -- The first call returns the word 1, which stays in the scratch word; the
  -- second call overwrites only the bytes it returns.
  let one := Source.wordToBytesBE 32 1
  let cases : List (Bool × List Source.Byte × List Source.Byte × String) := [
    (true, one, one, "ok"),
    (true, one, Source.wordToBytesBE 32 0, "failed"),
    -- Thirty-one returned zero bytes keep the previous word's last byte: 1.
    (true, one, List.replicate 31 0, "ok"),
    -- One returned 0x01 byte over the previous word: 0x01 00..00 01, not 1.
    (true, one, [1], "failed"),
    (false, [0xab, 0xcd], one, "bubble")]
  for (success, first, second, expect) in cases do
    let responder := Source.responderOfResults [
      {kind := .call, target := 0xbeef, calldata := transfer 9, success, output := first},
      {kind := .call, target := 0xbeef, calldata := transfer 10, success := true, output := second}] []
    let some tree := Source.ABI.Contract.callWithSelfDispatch 30000 c.core (.name "send")
        Source.State.empty [.word 0xbeef]
      | throw (IO.userError "missing method")
    match expect, Source.SolI.runWith responder tree with
    | "ok", .ok (.returned _ []) => pure ()
    | "failed", .ok (.reverted _ (.custom "SafeERC20FailedOperation" [.word 0xbeef])) => pure ()
    | "bubble", .ok (.reverted _ (.raw bytes)) =>
      unless bytes == first do throw (IO.userError "call failure data changed")
    | _, .ok (.reverted _ err) =>
      throw (IO.userError s!"{expect} after {second.length} bytes: unexpected revert {reprStr err}")
    | _, .ok (.returned _ _) => throw (IO.userError s!"{expect} after {second.length} bytes: unexpected success")
    | _, _ => throw (IO.userError s!"{expect} after {second.length} bytes: unexpected outcome")
""")
        # A near miss keeps the original rejection.
        with self.assertRaisesRegex(Unsupported, r'scratch word depends on memory before the assembly block'):
            self.lowered(self.OPTIONAL.replace('OFFSET', '1'), 'Optional')

    def test_two_selector_guarded_fallback(self):
        # EscalationGame's fallback gates two selectors.
        source = """
pragma solidity 0.8.35;
contract Gate {
    address immutable delegate_;
    constructor(address d) { delegate_ = d; }
    fallback() external {
        address delegateAddress = delegate_;
        uint256 first = 0x11111111;
        uint256 second = 0x22222222;
        assembly ('memory-safe') {
            let selector := shr(224, calldataload(0))
            if iszero(or(eq(selector, first), eq(selector, SECOND))) {
                revert(0, 0)
            }
            let pointer := mload(0x40)
            calldatacopy(pointer, 0, calldatasize())
            if iszero(delegatecall(gas(), delegateAddress, pointer, calldatasize(), 0, 0)) {
                returndatacopy(pointer, 0, returndatasize())
                revert(pointer, returndatasize())
            }
            returndatacopy(pointer, 0, returndatasize())
            return(pointer, returndatasize())
        }
    }
}
"""
        lowered = self.lowered(source.replace('SECOND', 'second'), 'Gate')
        self.assertFalse(any(b.get('nodeType') == 'InlineAssembly' for b in walk(lowered)))
        fallback = next(f for f in walk(lowered) if f.get('kind') == 'fallback')
        checks = [x for x in walk(fallback) if x.get('nodeType') == 'BinaryOperation' and x['operator'] == '==']
        self.assertEqual(sorted(c['rightExpression']['name'] for c in checks), ['first', 'second'])
        # Comparing the selector with itself is not a gate.
        with self.assertRaises(Unsupported):
            self.lowered(source.replace('SECOND', 'selector'), 'Gate')


if __name__ == '__main__':
    compiler = sys.argv.pop(1) if len(sys.argv) > 1 else 'solc'
    unittest.main()
