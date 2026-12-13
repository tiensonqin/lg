# Compiler correctness and performance plan

Baseline commit `da36801`. This work keeps the OCaml toolchain and clj-core
runtime. The language reference lives in [spec.md](spec.md).

## Delivery sequence

1. **Protect build and symbol identity.** Diagnose globals that lower to
   the same OCaml name. Test two programs sharing a build directory, output
   replacement, and changes between native and bytecode builds.
2. **Preserve strict evaluation.** Introduce a typed A-normalization step
   before mode analysis. Evaluate strict operands once from left to right,
   including collection elements, higher-order calls, predicates and string
   operations. Preserve conditional execution, lazy sequence production,
   tail calls and builder optimizations.
3. **Keep parametric values typed.** Distinguish quantified variables from
   dynamic values. Check local let generalization with the value restriction.
   Verify identity on closures, variants, vectors and lazy sequences across
   modules. Keep representation-dependent operations explicit and reject
   unsupported dynamic conversions at check time.
4. **Consolidate primitives.** Share argument contracts across inference
   and emission, starting with strings and first-class operations. Move
   derived operations into lg where the language can express their contracts.
   Keep the public calling convention and test direct and higher-order uses.
5. **Test semantics and measure cost.** Compare the production inferencer
   against the pure Algorithm W model on their common language. Add observable
   behavior checks alongside the emit matrix. Compare native lg with direct
   OCaml and clj-core for allocation, GC, generic calls, persistent and fused
   updates, batch processing, nested updates, queries and incremental indexing.
6. **Verify and document.** Run the complete suite, emission matrix, Lean
   verification, differential tests and benchmarks. Review generated code,
   check native and bytecode behavior and exercise available alternate
   backends. Update the README, specification, implementation notes and
   changelog with semantics, measured results and remaining limitations.

## Acceptance criteria

The baseline probes must retain every side effect exactly once. A lazy map
followed by identity and first must invoke the mapper once. An identity
function must preserve callable and variant values. Invalid substring
arguments and colliding definitions must fail in lg. A successful rebuild
must run the requested program. Performance measurements must verify results
and identify the toolchain and workload. The Lean theorems apply to the pure
model. The differential tests cover its correspondence with the compiler.

## Execution record

Completed on 2026-12-13 against the baseline above. The changes are in
the compiler, library, tests, CI workflow and reference documentation.

| Step | Evidence |
|---|---|
| 1 | The `foo-bar` and `foo_bar` collision produces E100. Building A into the first target, B into the second, then B into the first prints A, B, B. The cache regression also switches bytecode and native builds and replaces the executable externally. |
| 2 | [Evaluation tests](../test/evaluation.lg) check call order, delayed computation, short-circuiting, exception scopes and collection elements. The original predicate and substring counters both end at 1. The value captured by `constantly` is computed once. |
| 3 | [Parametric tests](../test/parametric.lg) preserve closures, variants and vectors. Taking the first mapped element calls the mapper once with or without identity, including across a generated interface. The [interface check](../test/check_parametric.sh) scans the generated program for dynamic adapters and eager realization. |
| 4 | [Shared contracts](../src/primitive.ml) cover non-regex string operations and predicates. [Derived functions](../lib/core.lg) include composition, juxtaposition, single-prefix partial application, interposition, frequencies and grouping. Variable-arity partial application and collection-specific operations still have compiler support. |
| 5 | The [differential test](../tools/hm_diff.py) found zero mismatches on 141 expressions. All nine [allocation benchmarks](../bench/ALLOC.md) matched their OCaml and fixed reference checksums. |
| 6 | The main suite passed 188 checks. The emission matrix built all 321 accepted programs and recorded 80 front-end rejections. The Lean snapshot and proofs passed. The README, specification, design notes, changelog, and generated OCaml fixtures were updated. |

## Reproduction and scope

Use the repository dependencies with OCaml 5.5.0 and Dune 3.25.0.
The proof and differential commands need elan and the pinned Lean
4.37.0-rc2 toolchain. Run from the repository root.

```sh
opam exec -- dune build
opam exec -- ./test.sh
opam exec -- python3 test/emit_matrix.py
bash tools/verify-unify-lean.sh
python3 tools/hm_diff.py
opam exec -- bench/run_alloc.sh
```

The differential corpus includes integers, lexical variables, unary
functions, applications and non-recursive lets. It compares rejection
and alpha-normalized result types from generated interfaces with
`w_infer`. Of 141 expressions, both sides rejected 77. The value
restriction limits direct comparison with the pure model. The proofs
cover the model. Differential testing provides evidence about the
production implementation on the tested subset.

The local run exercised native OCaml, bytecode and Melange with Node.
OxCaml emission succeeded for 50 test programs. The Wasm example also
emitted successfully. An OxCaml switch and `wasm_of_ocaml` were
unavailable, so these two backends still need execution on equipped
hosts. Use `test/oxcaml_smoke.sh` and the Wasm lane of `test.sh`.
