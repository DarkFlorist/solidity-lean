/-
`evm-interaction`: the standalone language-of-composition package.

Verbatim extraction of evm-compiler's `EvmCompiler.Simulation.*` framework
(the free interaction monad, `Query`/`Answer`, `OpenWorld`, `ForwardRel` and its
composition lemmas). The `EvmCompiler.Simulation.*` namespaces and declaration
names are preserved byte-for-byte so a hash-check can prove drift-freedom and so
evm-compiler's frozen theorem statements stay textually unchanged when it later
adopts this package. Depends only on the pinned EVMYulLean + Mathlib.
-/
import EvmCompiler.Simulation.Interaction
import EvmCompiler.Simulation.OpenWorld
import EvmCompiler.Simulation.Outcome
