# LG compiler and DataScript integration plan

Baseline LG `7ee57ae`, DataScript LG `0f635073803a37739738cd68f67e21d557825949`.
The [SQLite implementation notes](https://github.com/tiensonqin/datascript-lg/blob/0f635073803a37739738cd68f67e21d557825949/docs/lg-sqlite-implementation-notes.md)
describe the motivating cases. The compiler under test must come from this checkout.

## Work and acceptance criteria

1. **Branch inference and code generation.** Infer recursive unit results
   and non-returning branches without losing option joins. Preserve lazy
   sequences when either arm is empty. Check both orders with observable
   counters. Handle declared forward references across definition groups
   safely, reject unsafe initialization cycles before emission, correct both
   forms of `repeatedly`, and report inference stack exhaustion with a location.
2. **Single-pass streams.** Provide `uncons`, scoped cleanup, and ordered
   merge. Check stateful inputs, early exit, exceptions, and real SQLite
   cursors. Keep lazy host resources outside Lean execution.
3. **Type identity and patterns.** Resolve nominal types using their defining
   modules, including SQLite return codes, aliases, host handles and unit
   callbacks. Test nested constructor patterns, fallthrough and bindings.
   Support byte and Unicode escapes with checked diagnostics.
4. **Allocation and storage.** Measure persistent and builder-backed map
   updates. Check that escaping aliases stay persistent. Profile DataScript
   imports, retain atomic transaction semantics and compare results against
   the baseline. Provide binary-safe FFI support and reusable ordered codec
   helpers without introducing a second collection runtime.
5. **Downstream tests.** Pin a reproducible DataScript revision. Run the
   candidate compiler through codec properties, transaction and cursor
   checks, crash recovery, concurrent compaction, corruption, and generated
   Lean checks in isolation locally and in CI.
6. **Release checks.** Update the specification, implementation notes,
   examples, changelog, and benchmark instructions. Run LG tests, the
   emission matrix, proof and inference comparisons, benchmarks and
   downstream verification. Record measured outcomes and toolchain limits.

## Running the checks

Use the OCaml switch that builds LG. The native checks need clj-core,
rrbvec, ocamlfind, a C compiler, pkg-config and the SQLite and zstd
development packages. The public interop probe also needs the sqlite3
OCaml package. The private runner uses elan with Lean 4.35.0.

```sh
opam exec -- bash test/downstream/sqlite.sh
elan toolchain install leanprover/lean4:v4.35.0
opam exec -- python3 test/downstream/datascript.py
opam exec -- python3 test/downstream/datascript.py --bench
```

The runner builds `bin/lg.exe` here and archives the revision in
[the pin](../test/downstream/datascript-lg.rev) from a sibling clone
of `tiensonqin/datascript-lg`. Pass `--repo /path/to/clone` to change
the path. Fetch that commit first in shallow checkouts. Local edits,
installed compilers and downstream dependency directories are ignored.
The temporary copy gets unique SQLite paths and two extra cursor checks.
An early close must let the downstream compaction tests run. The proof
step generates the core from source and checks all 11 axiom reports.
It excludes the separate Veil model and the external OCaml oracle.

CI runs the public SQLite probe on pull requests. On pushes and manual
runs on the upstream `main` branch, the private suite checks out the pin
using a dedicated read-only SSH deploy key. Register the public key in
`tiensonqin/datascript-lg` under Settings → Deploy keys, leaving write
access disabled. Store the private key in the `tiensonqin/lg` Actions
repository secret `DATASCRIPT_LG_DEPLOY_KEY`. To rotate the key, add
the replacement, update the secret, verify a successful main run, then
remove the old deploy key.

The checkout does not persist credentials. A failed private checkout
fails the job. Public logs omit private compiler output. When updating
the pin, review the upstream scripts, temporary file paths, cursor
fixture and proof set together.

## Native measurements

`--bench` runs the pinned 10,000-row import, one incremental transaction
and five pagination processes. It checks page sizes and reports allocated
bytes around the DataScript populate call. On macOS `/usr/bin/time -l`
reports peak resident bytes for the entire populate process, including
the relational comparison. On Linux `/usr/bin/time -v` reports KiB.
These numbers measure different things. Neither is a live heap estimate.

For native sampling, build the application with `lg build` and run
`lg symbols app.lg -I lib > symbols.tsv` with the same include paths.
Sample the process with `sample PID 5` on macOS or `perf record -g -p PID`
on Linux. Match a native prefix such as `camlDeclare_split$ping` to the
second and third columns for the source name and location. Native suffixes
vary by build. Inlined functions and anonymous closures can lack a distinct
sampled frame.

[ordered.lg](../lib/ordered.lg) encodes host integers as sign-adjusted
eight-byte keys and byte strings with escaped zeroes and a terminator.
The decoders reject malformed keys. The format preserves byte ordering
and is independent of DataScript's versioned on-disk format. Keep the
SQLite shim for output pointers, lifetimes and compression.

## Execution record

The native regression cases cover recursive unit and exception branches,
both empty-collection orders, declarations split by initializers, cursor
cleanup on normal and exceptional exits, alias-safe map updates, nested
patterns, ordered key round trips and binary C calls. The public SQLite
program steps a real in-memory statement and checks the returned integer.

The pinned private suite passed 61 upstream assertions and two additional
cursor assertions. It checked a single-pass prefix (100 then 99), a fold
of all 100 rows, compaction, recovery and all 11 generated correspondence
proofs. In the sibling checkout the list conversion now folds the cursor
directly. That edit also passed the upstream storage checks with its
locked compiler `fc2f8e2`.

Three alternating runs on macOS arm64 with OCaml 5.5.1 gave these
medians for the pinned import. Each returned 20 rows per page.

| Measurement | LG `7ee57ae` | Candidate |
| --- | ---: | ---: |
| Populate time | 52.60 ms | 55.12 ms |
| DataScript allocation (rounded) | 77.15 MB | 77.15 MB |
| Populate process peak RSS | 28,819,456 B | 28,786,688 B |
| DataScript database size | 520,192 B | 520,192 B |

The timings overlap across runs. This experiment establishes no
end-to-end improvement. The [counter benchmark](../bench/ALLOC.md)
exercises LG maps. The downstream pure transaction model uses its own
persistent tree and retains the transaction report. Reducing its peak
live set needs a separate representation change with proof and workload
coverage. No transaction chunking, journal change or disk format change
was made. Host streams and native handles stay outside the Lean core.

## Verification

The full native suite passed 211 checks on OCaml 5.5.0 with the Wasm
case skipped because `wasm_of_ocaml` was absent. With OCaml 5.5.1 the
414-case emission matrix had 331 accepted programs, 83 inference
rejections and no emission failures. The Algorithm W snapshot reproduced
and the differential run found no mismatches across 141 terms. Both
benchmark scales passed all ten checksums. The private suite ran locally.
Remote execution uses the read-only deploy key described above.

The original cache-inference stack failure did not recur with these
sources. The diagnostic regression exercises excessive nesting with
a constrained stack. Inference identifies the offending top-level form.
Exhaustion earlier in the pipeline can only identify the source file.
