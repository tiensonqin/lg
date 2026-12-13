# Native allocation and GC benchmarks

From the repository root, run the compiler and benchmarks under the same
OCaml switch as the test suite.

```sh
opam exec -- bench/run_alloc.sh --quick
opam exec -- bench/run_alloc.sh
opam exec -- bench/run_alloc.sh --reps 5
```

The script builds [the lg workloads](alloc_lg_workloads.lg), compiles
[the OCaml driver](alloc_driver.ml) against the generated units, and
links them into one executable. Set `LG_ALLOC_KEEP=1` to inspect the
generated code. Each workload has a handwritten OCaml control using
the same collection operations. The builder control uses the same
runtime builder functions as lg.

After warmup the driver runs three repetitions by default. It reports
the fastest run with its allocation and GC counts. It flags differences
in counters across runs and fails if a checksum differs from the other
implementation or the fixed reference result. CI runs the quick scale.
Timings and GC frequency depend on the host and are diagnostic only.

The driver uses deltas of `Gc.counters` to estimate allocated bytes as
`(minor_words + major_words - promoted_words) * word_bytes`. Collection
counts are deltas of `Gc.quick_stat`. Bytes per operation include the
loop and measurement overhead. Native GC counters are approximate.

## Reference run

OCaml 5.5.0, Darwin arm64, 64-bit words, default scale, three repetitions.
All nine checksums matched. The minor and major GC counts were identical
for the two implementations in each row.

| Workload | Operations | lg bytes/op | OCaml bytes/op | Minor GC | Major GC |
|---|---:|---:|---:|---:|---:|
| Vector, typed identity | 1,500 | 18.453 | 18.453 | 0 | 0 |
| Vector, polymorphic identity | 1,500 | 18.453 | 18.453 | 0 | 0 |
| Sequence, polymorphic identity | 1,500 | 28,774.528 | 28,774.528 | 20 | 0 |
| Vector append, builder | 500,000 | 38.287 | 38.287 | 14 | 6 |
| Vector append, persistent | 500,000 | 219.863 | 219.863 | 54 | 4 |
| Nested map update | 30,000 | 960.525 | 960.525 | 14 | 1 |
| Batched graph transactions | 1,536 | 6,463.583 | 6,332.589 | 4 | 0 |
| Graph query scan | 4,000 | 367.534 | 364.044 | 0 | 0 |
| Incremental label index | 5,000 | 19,345.253 | 19,281.246 | 47 | 3 |

Each identity iteration takes a count and an indexed read over a 128-item
input. The sequence case traverses a lazy view for these operations.
Use the first two rows to isolate the cost of polymorphism. The sequence
case measures the cost of choosing a different collection interface.

The builder path used about 83% fewer bytes per append. Persistent updates
remain necessary when an old value is still live. In the graph benchmark
each of the 24 batches performs 48 mutations and queries 16 labels.
The query-only row counts one operation per label. The index row counts
one node relabeling per operation. These are synthetic workloads and do
not include database I/O or transactions against an external service.
