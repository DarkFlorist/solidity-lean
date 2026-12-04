"""Exercise source-graph linking with analyzed standard JSON."""

import copy
import os
import unittest

from muldiv import compile_solc, importer


class DirectImportTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.compiler = os.environ.get("SOLC", "solc")
        cls.sources = {
            "App.sol": '''
                pragma solidity ^0.8.28;
                import {Base} from "./Base.sol";
                contract App is Base {}
            ''',
            "Base.sol": '''
                pragma solidity ^0.8.28;
                import {Token} from "./Token.sol";
                contract Base {
                    function peer() external pure returns (Token) {
                        return Token(address(0));
                    }
                }
                contract Unrelated {
                    function skip() external pure { assembly { pop(0) } }
                }
            ''',
            "Token.sol": '''
                pragma solidity ^0.8.28;
                interface Token {}
            ''',
        }
        cls.output = compile_solc(cls.compiler, cls.sources, {"*": {"": ["ast"]}})

    def test_qualifies_struct_types_in_abi_decode(self):
        source = """
            pragma solidity ^0.8.28;
            contract Decoder {
                struct Item { uint256 value; }
                function read(bytes calldata payload) external pure returns (uint256) {
                    Item[] memory items = abi.decode(payload, (Item[]));
                    return items[0].value;
                }
            }
        """
        output = compile_solc(
            self.compiler, {"Decoder.sol": source}, {"*": {"": ["ast"]}},
        )
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Decoder.sol", "Decoder")
        lean = importer.render_module(ast, "Decoder.sol", "Decoder", "DirectImport", True)
        self.assertIn(
            'TupleItem.value (Expr.typeName (Ty.array (Ty.user ({ segments := ["Decoder", "Item"] })) (none)))',
            lean,
        )

    def test_links_transitive_declarations_without_editing_bodies(self):
        original = copy.deepcopy(self.output)
        graph = importer.AnalyzedSourceGraph(self.output)
        ast = graph.for_contract("App.sol", "App")
        declarations = importer.contract_definitions(ast)
        self.assertEqual([node["name"] for node in declarations], ["App", "Base", "Token"])
        self.assertIs(declarations[1], graph.units["Base.sol"]["nodes"][2])
        lean = importer.render_module(ast, "App.sol", "App", "DirectImport", True)
        self.assertIn('name := "Base"', lean)
        self.assertIn('name := "Token"', lean)
        self.assertEqual(self.output, original)

    def test_reports_missing_dependency(self):
        output = copy.deepcopy(self.output)
        del output["sources"]["Token.sol"]
        graph = importer.AnalyzedSourceGraph(output)
        with self.assertRaisesRegex(importer.ImportError, "missing from analyzed sources"):
            graph.for_contract("App.sol", "App")

    def test_resolves_named_and_source_unit_aliases(self):
        sources = {
            **self.sources,
            "App.sol": self.sources["App.sol"]
            .replace("{Base}", "{Base as Parent}")
            .replace("is Base", "is Parent")
            .replace(
                "contract App is Parent {}",
                'import * as T from "./Token.sol"; contract App is Parent {'
                'function v() external pure returns (T.Token) {return T.Token(address(0));}}',
            ),
        }
        output = compile_solc(self.compiler, sources, {"*": {"": ["ast"]}})
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("App.sol", "App")
        lean = importer.render_module(ast, "App.sol", "App", "DirectImport", True)
        self.assertIn('base := { segments := ["Base"] }', lean)
        self.assertIn('Ty.user ({ segments := ["Token"] })', lean)
        self.assertNotIn('"Parent"', lean)
        self.assertNotIn('"T"', lean)

    def test_keeps_same_named_interfaces_distinct(self):
        sources = {
            **self.sources,
            "App.sol": self.sources["App.sol"].replace(
                "contract App is Base {}",
                'import {Peer} from "./Peer.sol"; contract App is Base, Peer {}',
            ),
            "Peer.sol": '''
                pragma solidity ^0.8.28;
                import {Token} from "./OtherToken.sol";
                contract Peer {
                    function alternate() external pure returns (Token) {
                        return Token(address(0));
                    }
                }
            ''',
            "OtherToken.sol": 'pragma solidity ^0.8.28; interface Token {}',
        }
        output = compile_solc(self.compiler, sources, {"*": {"": ["ast"]}})
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("App.sol", "App")
        lean = importer.render_module(ast, "App.sol", "App", "DirectImport", True)
        for unit in ("Token.sol", "OtherToken.sol"):
            self.assertIn(f'name := "#source:{unit}:Token"', lean)
            self.assertIn(f'Ty.user ({{ segments := ["#source:{unit}:Token"] }})', lean)
        self.assertNotIn('Ty.user ({ segments := ["Token"] })', lean)

    def test_resolves_free_declarations_through_import_aliases(self):
        sources = {
            "App.sol": '''
                pragma solidity ^0.8.28;
                import {increase as bump} from "./Helpers.sol";
                import * as Helpers from "./Helpers.sol";
                contract App {
                    function value() external pure returns (uint256) {
                        Helpers.Pair memory p = Helpers.Pair(Helpers.START);
                        return bump(p.value);
                    }
                }
            ''',
            "Helpers.sol": '''
                pragma solidity ^0.8.28;
                struct Pair { uint256 value; }
                uint256 constant START = 7;
                function increase(uint256 n) pure returns (uint256) { return n + 1; }
            ''',
        }
        output = compile_solc(self.compiler, sources, {"*": {"": ["ast"]}})
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("App.sol", "App")
        lean = importer.render_module(ast, "App.sol", "App", "DirectImport", True)
        self.assertIn('Ty.user ({ segments := ["Pair"] })', lean)
        self.assertIn('Expr.ident "START"', lean)
        self.assertIn('Expr.ident "increase"', lean)
        self.assertNotIn('Expr.ident "Helpers"', lean)
        self.assertNotIn('Expr.ident "bump"', lean)

    def test_imports_yul_word_bindings_without_solidity_rewrites(self):
        source = """
            pragma solidity ^0.8.28;
            contract Words {
                function limbs(uint256 a, uint256 b)
                    external pure returns (uint256 high, uint256 low) {
                    assembly ("memory-safe") {
                        let mm := mulmod(a, b, not(0))
                        low := mul(a, b)
                        high := sub(sub(mm, low), lt(mm, low))
                    }
                }
            }
        """
        output = compile_solc(
            self.compiler, {"Words.sol": source}, {"*": {"": ["ast"]}},
        )
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Words.sol", "Words")
        lean = importer.render_module(ast, "Words.sol", "Words", "DirectImport", True)
        self.assertIn('Stmt.inlineYul { externals := ["a", "b", "high", "low"]', lean)
        self.assertIn('.declare "mm" (.mulmod (.read (.external 0))', lean)
        self.assertIn('.assign (.external 2) (.binary .sub', lean)

    def test_imports_scratch_revert_and_rejects_out_of_range_store(self):
        source = """
            pragma solidity ^0.8.28;
            contract PanicFixture {
                function panic(uint256 code) external pure {
                    assembly ("memory-safe") {
                        mstore(0, 0x4e487b71)
                        mstore(32, code)
                        revert(28, 36)
                    }
                }
            }
        """

        def render(text):
            output = compile_solc(
                self.compiler, {"Panic.sol": text}, {"*": {"": ["ast"]}},
            )
            graph = importer.AnalyzedSourceGraph(output)
            ast = graph.for_contract("Panic.sol", "PanicFixture")
            return importer.render_module(ast, "Panic.sol", "PanicFixture", "DirectImport", True)

        self.assertIn('.mstore (.literal 32) (.read (.external 0)), .revert (.literal 28) (.literal 36)', render(source))
        overlapping = render(source.replace("mstore(32, code)", "mstore(33, code)"))
        self.assertIn(".mstore (.literal 33)", overlapping)

    def test_imports_free_memory_pointer_store(self):
        source = """
            pragma solidity ^0.8.28;
            contract MemoryFixture {
                function advance(uint256 count) external pure {
                    assembly ("memory-safe") {
                        mstore(0x40, add(mload(0x40), count))
                    }
                }
            }
        """
        output = compile_solc(
            self.compiler, {"Memory.sol": source}, {"*": {"": ["ast"]}},
        )
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Memory.sol", "MemoryFixture")
        lean = importer.render_module(ast, "Memory.sol", "MemoryFixture", "DirectImport", True)
        self.assertIn(".mstore (.literal 64) (.binary .add (.mload (.literal 64))", lean)

    def test_imports_computed_temporary_memory_offsets(self):
        source = """
            pragma solidity ^0.8.28;
            contract MemoryFixture {
                function shifted(uint256 word) external pure returns (uint256 result) {
                    assembly ("memory-safe") {
                        let ptr := mload(0x40)
                        mstore(add(ptr, 32), word)
                        result := mload(add(ptr, 33))
                    }
                }
            }
        """
        output = compile_solc(
            self.compiler, {"Memory.sol": source}, {"*": {"": ["ast"]}},
        )
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Memory.sol", "MemoryFixture")
        lean = importer.render_module(ast, "Memory.sol", "MemoryFixture", "DirectImport", True)
        self.assertIn('.declare "ptr" (.mload (.literal 64))', lean)
        self.assertIn('.mstore (.binary .add (.read (.local "ptr")) (.literal 32))', lean)
        self.assertIn('.mload (.binary .add (.read (.local "ptr")) (.literal 33))', lean)

    def test_imports_native_staticcall_and_gas(self):
        source = """
            pragma solidity ^0.8.28;
            contract CallFixture {
                function callIdentity(uint256 input) external view returns (bool success, uint256 output) {
                    assembly ("memory-safe") {
                        mstore(0, input)
                        success := staticcall(gas(), 4, 0, 32, 32, 32)
                        output := mload(32)
                    }
                }
            }
        """
        output = compile_solc(
            self.compiler, {"Call.sol": source}, {"*": {"": ["ast"]}},
        )
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Call.sol", "CallFixture")
        lean = importer.render_module(ast, "Call.sol", "CallFixture", "DirectImport", True)
        self.assertIn(
            '.assign (.external 1) (.staticcall .gas (.literal 4) (.literal 0) '
            '(.literal 32) (.literal 32) (.literal 32))', lean,
        )

    def test_imports_native_address_and_calldata_reads(self):
        source = """
            pragma solidity ^0.8.28;
            contract ContextFixture {
                function inspect() external view returns (address self, uint256 size, uint256 word) {
                    assembly ("memory-safe") {
                        self := address()
                        size := calldatasize()
                        word := calldataload(1)
                    }
                }
            }
        """
        output = compile_solc(
            self.compiler, {"Context.sol": source}, {"*": {"": ["ast"]}},
        )
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Context.sol", "ContextFixture")
        lean = importer.render_module(ast, "Context.sol", "ContextFixture", "DirectImport", True)
        self.assertIn(".assign (.external 0) .address", lean)
        self.assertIn(".assign (.external 1) .calldatasize", lean)
        self.assertIn(".assign (.external 2) (.calldataload (.literal 1))", lean)

    def test_imports_native_calldata_forwarding(self):
        source = """
            pragma solidity ^0.8.28;
            contract ForwardingFixture {
                function forward(address target) external {
                    assembly ("memory-safe") {
                        let ptr := mload(0x40)
                        calldatacopy(ptr, 0, calldatasize())
                        if iszero(delegatecall(gas(), target, ptr, calldatasize(), 0, 0)) {
                            returndatacopy(ptr, 0, returndatasize())
                            revert(ptr, returndatasize())
                        }
                    }
                }
            }
        """
        output = compile_solc(
            self.compiler, {"Forward.sol": source}, {"*": {"": ["ast"]}},
        )
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Forward.sol", "ForwardingFixture")
        lean = importer.render_module(ast, "Forward.sol", "ForwardingFixture", "DirectImport", True)
        self.assertIn('.calldataCopy (.read (.local "ptr")) (.literal 0) .calldatasize', lean)
        self.assertIn("(.delegatecall .gas (.read (.external 0))", lean)

    def test_imports_native_memory_array_length_write(self):
        source = """
            pragma solidity ^0.8.28;
            contract CarryFixture {
                struct Leaf { uint256 id; }
                function truncate(Leaf[] memory leaves, uint256 count) internal pure {
                    assembly ("memory-safe") {
                        mstore(leaves, count)
                    }
                }
            }
        """
        output = compile_solc(
            self.compiler, {"Carry.sol": source}, {"*": {"": ["ast"]}},
        )
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Carry.sol", "CarryFixture")
        lean = importer.render_module(ast, "Carry.sol", "CarryFixture", "DirectImport", True)
        self.assertIn('externals := ["leaves", "count"]', lean)
        self.assertIn(".mstore (.read (.external 0)) (.read (.external 1))", lean)

    def test_imports_native_logs(self):
        source = """
            pragma solidity ^0.8.28;
            contract LogFixture {
                function publish(bytes memory data, uint256 signature) external {
                    assembly ("memory-safe") {
                        log4(add(data, 32), mload(data), signature, 2, 3, 4)
                        log0(0, 0)
                    }
                }
            }
        """
        output = compile_solc(
            self.compiler, {"Log.sol": source}, {"*": {"": ["ast"]}},
        )
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Log.sol", "LogFixture")
        lean = importer.render_module(ast, "Log.sol", "LogFixture", "DirectImport", True)
        self.assertIn("[(.read (.external 1)), (.literal 2), (.literal 3), (.literal 4)]", lean)
        self.assertIn(".log (.literal 0) (.literal 0) []", lean)

    def test_imports_native_clone_binding_decoding(self):
        source = """
            pragma solidity ^0.8.28;
            contract CloneFixture {
                function fail() external pure { assembly { invalid() } }
                function bindings(uint256 offset) external view returns (uint248 universe, address token) {
                    assembly ("memory-safe") {
                        let ptr := mload(0x40)
                        extcodecopy(address(), ptr, offset, 51)
                        universe := shr(8, mload(ptr))
                        token := shr(96, mload(add(ptr, 31)))
                    }
                }
            }
        """
        output = compile_solc(
            self.compiler, {"Clone.sol": source}, {"*": {"": ["ast"]}},
        )
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Clone.sol", "CloneFixture")
        lean = importer.render_module(ast, "Clone.sol", "CloneFixture", "DirectImport", True)
        self.assertIn('externals := ["offset", "universe", "token"]', lean)
        self.assertIn('.extcodecopy .address (.read (.local "ptr"))', lean)
        self.assertIn(".assign (.external 1) (.binary .shr (.literal 8)", lean)
        self.assertIn("body := [.invalid]", lean)

    def test_imports_native_storage_slot_assignment(self):
        source = """
            pragma solidity ^0.8.28;
            contract SlotFixture {
                struct Cell { uint256 value; }
                function cell(bytes32 slot) internal pure returns (Cell storage result) {
                    assembly ("memory-safe") {
                        result.slot := slot
                    }
                }
                function copy(Cell storage store) internal pure returns (Cell storage result) {
                    assembly ("memory-safe") {
                        result.slot := store.slot
                    }
                }
            }
        """
        output = compile_solc(
            self.compiler, {"Slot.sol": source}, {"*": {"": ["ast"]}},
        )
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Slot.sol", "SlotFixture")
        lean = importer.render_module(ast, "Slot.sol", "SlotFixture", "DirectImport", True)
        self.assertIn('externals := ["slot", "result"], storageSlots := [1]', lean)
        self.assertIn(".assign (.external 1) (.read (.external 0))", lean)
        self.assertIn('externals := ["store", "result"], storageSlots := [0, 1], storageSlotReads := [0]', lean)

    def test_qualifies_nested_struct_fields_in_external_abi_types(self):
        sources = {
            "Permit.sol": """
                pragma solidity ^0.8.28;
                interface IPermit {
                    struct Token { address token; uint256 amount; }
                    struct Permit { Token[] tokens; uint256 nonce; }
                }
            """,
            "Consumer.sol": """
                pragma solidity ^0.8.28;
                import {IPermit} from "./Permit.sol";
                contract Consumer {
                    struct Token { bool unrelated; }
                    function digest(IPermit.Permit calldata permit) external pure returns (bytes32) {
                        return keccak256(abi.encode(permit));
                    }
                }
            """,
        }
        output = compile_solc(self.compiler, sources, {"*": {"": ["ast"]}})
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Consumer.sol", "Consumer")
        lean = importer.render_module(ast, "Consumer.sol", "Consumer", "DirectImport", True)
        self.assertIn('Ty.array (Ty.user ({ segments := ["IPermit", "Token"] })) (none)', lean)

    def test_imports_native_keccak_and_pop(self):
        source = """
            pragma solidity ^0.8.28;
            contract HashFixture {
                function digest(bytes memory data) external pure returns (bytes32 result) {
                    assembly ("memory-safe") {
                        pop(data)
                        result := keccak256(add(data, 32), mload(data))
                    }
                }
            }
        """
        output = compile_solc(
            self.compiler, {"Hash.sol": source}, {"*": {"": ["ast"]}},
        )
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Hash.sol", "HashFixture")
        lean = importer.render_module(ast, "Hash.sol", "HashFixture", "DirectImport", True)
        self.assertIn(".pop (.read (.external 0))", lean)
        self.assertIn(".assign (.external 1) (.keccak256", lean)

    def test_imports_native_calldata_struct_pointer(self):
        source = """
            pragma solidity ^0.8.28;
            contract CalldataFixture {
                struct Pair { uint256 first; uint256 second; }
                function digest(uint256 prefix, Pair calldata pair) external pure returns (bytes32 result) {
                    assembly ("memory-safe") {
                        pop(prefix)
                        let ptr := mload(0x40)
                        calldatacopy(ptr, pair, 64)
                        result := keccak256(ptr, 64)
                    }
                }
            }
        """
        output = compile_solc(
            self.compiler, {"Calldata.sol": source}, {"*": {"": ["ast"]}},
        )
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Calldata.sol", "CalldataFixture")
        lean = importer.render_module(ast, "Calldata.sol", "CalldataFixture", "DirectImport", True)
        self.assertIn('externals := ["prefix", "pair", "result"], calldataPointers := [1]', lean)
        self.assertIn('.calldataCopy (.read (.local "ptr")) (.read (.external 1))', lean)

    def test_imports_native_memory_struct_aliases(self):
        source = """
            pragma solidity ^0.8.28;
            contract MemoryFixture {
                struct Cell { uint256 value; }
                function copy(Cell memory input) external pure returns (Cell memory result) {
                    assembly ("memory-safe") {
                        let ptr := mload(0x40)
                        mcopy(ptr, input, 32)
                        result := ptr
                        mstore(0x40, add(ptr, 32))
                    }
                }
            }
        """
        output = compile_solc(
            self.compiler, {"Memory.sol": source}, {"*": {"": ["ast"]}},
        )
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Memory.sol", "MemoryFixture")
        lean = importer.render_module(ast, "Memory.sol", "MemoryFixture", "DirectImport", True)
        self.assertIn('externals := ["input", "result"], memoryStructs := [0, 1]', lean)
        self.assertIn('.mcopy (.read (.local "ptr")) (.read (.external 0)) (.literal 32)', lean)

    def test_qualifies_inherited_struct_annotations_by_declaration(self):
        source = """
            pragma solidity ^0.8.28;
            contract State {
                struct Question { uint256 id; }
            }
            contract Book is State {
                function echo(Question calldata item) external pure returns (Question memory) {
                    return item;
                }
            }
            contract Consumer {
                struct Question { bool unrelated; }
                function read(Book book, Book.Question calldata item) external view returns (uint256) {
                    Book.Question memory result = book.echo(item);
                    return result.id;
                }
            }
        """
        output = compile_solc(
            self.compiler, {"Inherited.sol": source}, {"*": {"": ["ast"]}},
        )
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Inherited.sol", "Consumer")
        lean = importer.render_module(ast, "Inherited.sol", "Consumer", "DirectImport", True)
        inherited = 'Ty.user ({ segments := ["State", "Question"] })'
        self.assertIn(f'name := some "item", ty := {inherited}', lean)
        self.assertIn(f'name := some "result", ty := {inherited}', lean)
        self.assertNotIn('Ty.user ({ segments := ["Question"] })', lean)

    def test_imports_bytes_memory_and_contract_bindings(self):
        source = """
            pragma solidity ^0.8.28;
            interface Target {}
            contract ReferenceFixture {
                function peek(Target target, bytes memory data)
                    external view returns (bool success, uint256 output) {
                    assembly ("memory-safe") {
                        success := staticcall(gas(), target, add(data, 32), mload(data), 0, 32)
                        output := mload(0)
                    }
                }
            }
        """
        output = compile_solc(
            self.compiler, {"Reference.sol": source}, {"*": {"": ["ast"]}},
        )
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Reference.sol", "ReferenceFixture")
        lean = importer.render_module(ast, "Reference.sol", "ReferenceFixture", "DirectImport", True)
        self.assertIn('externals := ["target", "data", "success", "output"]', lean)
        self.assertIn('(.staticcall .gas (.read (.external 0))', lean)
        self.assertIn('(.mload (.read (.external 1)))', lean)

    def test_imports_call_failure_branch_and_returndata(self):
        source = """
            pragma solidity ^0.8.28;
            contract CallFixture {
                function invoke(address target, bytes memory data) external payable {
                    assembly ("memory-safe") {
                        let success := call(gas(), target, 7, add(data, 32), mload(data), 0, 0)
                        if iszero(success) {
                            let size := returndatasize()
                            let ptr := mload(0x40)
                            returndatacopy(ptr, 0, size)
                            revert(ptr, size)
                        }
                    }
                }
            }
        """
        output = compile_solc(
            self.compiler, {"Call.sol": source}, {"*": {"": ["ast"]}},
        )
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Call.sol", "CallFixture")
        lean = importer.render_module(ast, "Call.sol", "CallFixture", "DirectImport", True)
        self.assertIn('(.call .gas (.read (.external 0)) (.literal 7)', lean)
        self.assertIn('.ifThen (.isZero (.read (.local "success")))', lean)
        self.assertIn('.declare "size" .returndatasize', lean)
        self.assertIn('.returndataCopy (.read (.local "ptr"))', lean)

    def test_imports_constructor_byte_operations(self):
        source = """
            pragma solidity ^0.8.28;
            contract Chunk {
                constructor(bytes memory data) {
                    assembly ("memory-safe") {
                        let length := mload(data)
                        mstore8(add(data, 31), 0)
                        mcopy(add(data, 32), add(data, 32), length)
                        return(add(data, 31), add(length, 1))
                    }
                }
            }
        """
        output = compile_solc(
            self.compiler, {"Chunk.sol": source}, {"*": {"": ["ast"]}},
        )
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Chunk.sol", "Chunk")
        lean = importer.render_module(ast, "Chunk.sol", "Chunk", "DirectImport", True)
        self.assertIn('.mstore8 (.binary .add', lean)
        self.assertIn('.mcopy (.binary .add', lean)
        self.assertIn('.returnBytes (.binary .add', lean)

    def test_imports_code_copy_and_raw_creation(self):
        source = """
            pragma solidity ^0.8.28;
            contract Deployer {
                function clone(address carrier, bytes memory initCode, bytes32 salt)
                    external returns (address deployed) {
                    assembly ("memory-safe") {
                        let ptr := add(initCode, 32)
                        let size := mload(initCode)
                        extcodecopy(carrier, ptr, 1, size)
                        deployed := create2(0, ptr, size, salt)
                    }
                }
            }
        """
        output = compile_solc(
            self.compiler, {"Deploy.sol": source}, {"*": {"": ["ast"]}},
        )
        graph = importer.AnalyzedSourceGraph(output)
        ast = graph.for_contract("Deploy.sol", "Deployer")
        lean = importer.render_module(ast, "Deploy.sol", "Deployer", "DirectImport", True)
        self.assertIn('.extcodecopy (.read (.external 0)) (.read (.local "ptr"))', lean)
        self.assertIn('.create2 (.literal 0) (.read (.local "ptr"))', lean)
