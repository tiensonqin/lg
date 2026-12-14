# lg design contract

This document is the authoritative design contract for the lg language
(v2) and its emit-OCaml compiler. Read it before changing the language,
reader, type system, macro system, mode inference, or the emitter.

Language name: **lg**. Repository name: `lg2`. Source files use the `.lg`
extension; the toolchain binary is `lg`; the emitted runtime prelude
module is `Lg_rt`.

## 1. Syntax and reader

The reader produces Clojure-style forms; code is data and the AST is
built from the same literals the language manipulates.

Supported forms:

- **Scalars**: integers, floats, strings, booleans (`true`/`false`),
  `()`, characters.
- **Symbols**: `name`, `ns/name`, `alias/fn`.
- **Keywords**: `:name`, `:ns/name` — self-evaluating.
- **Lists** `( … )`: calls and special forms.
- **Vectors** `[ … ]`: vector literals and binding vectors.
- **Maps** `{ … }`: map literals.
- **Sets** `#{ … }`: set literals.
- **Metadata** `^T` / `^{ … }`: attaches type annotations or option maps
  to the following form (`^int x`, `^{:sig (fn [int -> int])} f`).
- **Quote** `'form`.
- **Syntax-quote** `` `form `` with `~` (unquote) and `~@`
  (unquote-splicing) — read as data and evaluated by the macro expander.
- **Comments**: `;` to end of line.

Special forms (v2): `def`, `defn`, `defmacro`, `fn`, `let`, `if`, `do`,
`quote`, `syntax-quote`, `ns`, `(:require …)`, `declare`, `defvariant`,
`defrecord`, `match`, `case`, `extern-type`, `ffi`, and atom ops
(`atom`, `deref`/`@`, `reset!`, `swap!`). There is deliberately no
`loop`/`recur` (named `fn` self-recursion + native TCO covers it), no
`set!` (atoms are the only mutable cell), and exceptions use `throw` and `try` as described in the specification.

## 2. Implicit modules

- **File = module.** Every `.lg` file is a module; the module name is
  derived from its path relative to the include roots (`util.lg` →
  module `Util`, `hello.lg` → module `Hello` in the emitted OCaml).
- **`(ns name …)` is optional.** A file without an `ns` form takes its
  module name from the path; when present, `ns` may carry `:require`
  clauses, but a bare top-level `(:require [ns :as alias])` form is also
  accepted.
- **Requires** are declared as `(:require [ns :as alias])` (also without
  `:as` for direct references). The compiler resolves them transitively:
  each required `.lg` file is read, expanded, inferred, and emitted to
  its own OCaml module inside the same output file. `-I dir` adds include
  roots.
- **Top-level definitions are public** unless a `.lgi` sidecar omits
  them — `.lgi` files define the module's export surface (§10).
- Emitted reference: `alias/f` in lg becomes a cross-module call
  (`Alias.f`) in OCaml.

Distinct global names that munge to the same OCaml identifier are an
E100 error within a module. The compiler checks values and type names in
separate namespaces. Locals get unique binder IDs.

## 3. Types: Hindley–Milner + annotations

- Inference generalizes functions and non-expansive values at top-level
  and local binding sites. `Typ.generalize` excludes free variables of
  surrounding schemes, including monomorphic captures and mutable cells.
  The value restriction leaves computed bindings monomorphic.
- Within a signature, named variables are shared and flexible. Inference
  can specialize them. An incompatible annotation fails during checking.
- `Infer.check_expr` resolves representation-sensitive uses before a
  scheme is published. Printing an unresolved parameter needs a dynamic
  tag. A function that only forwards that parameter remains polymorphic.
- **Heterogeneous literals → `TAny`.** A literal collection mixing
  element types (`[1 "two" :three]`) cannot get a single element type.
  Instead of failing or erasing to `Obj.magic`, it is typed `TAny` and
  boxed into **`Lg_rt.dyn` — a closed variant** (`DInt | DFloat | DStr |
  DBool | DKw | DSym | DVec of dyn vec | …`). Unboxing (`EUnbox`) is
  emitted only where the static type is known, as a checked projection —
  never a blind cast.
- **`Obj.magic` is forbidden** — in compiler, runtime, and emitted code,
  including aliases, wrappers, or generated helpers. Heterogeneity is
  always modeled with closed, statically-typed variants.

## 4. Macros: hygienic `defmacro`

- `defmacro` defines a compile-time function over forms, evaluated by a
  form-level evaluator inside the compiler.
- `syntax-quote` produces forms with `~`/`~@` substitution, exactly as in
  Clojure.
- **Hygiene is automatic.** Macro-introduced `let`/`fn` bindings cannot
  capture user variables. Implementation: a **mark table** tracks which
  symbols each expansion introduced; introduced identifiers are renamed
  with a unique **`__hN` suffix** per expansion site before typechecking
  and emission. `gensym` is exposed for cases that need a fresh name in
  macro output (e.g., avoiding free-variable capture).
- **Reference boundary.** Each mark also records the macro's *defining
  module*. An unqualified symbol inside a `syntax-quote` template —
  whether it names a global function or another macro — resolves in the
  macro's own module first, and only falls back to the caller's module.
  Call-site names can therefore never hijack a macro's internal
  references: `(h/w x)` always calls `hlib`'s `wrap` even when the
  caller defines its own `wrap` or its own `w` macro. Conversely, a
  bare (unmarked, user-written) name only ever resolves in the module
  that wrote it — macro calls are module-scoped, there is no shared
  "last macro wins" fallback. To emit a call to a macro from generated
  code, write it under `syntax-quote` so it carries the origin mark.
- Macros are expanded before inference; expansion is per-module and
  happens after reading, on raw forms. Expansion threads the expanding
  macro's module through a dynamically-bound value (like Clojure's
  `*ns*`), so nested macro calls keep their own boundary.
- **Multi-arity `defmacro`** — `(defmacro m ([x] …) ([x y] …))` selects
  the clause whose arity accepts the call's argument count, like
  `defn`. Each clause is an independent body (a `& rest` clause accepts
  at least its fixed params); an optional docstring may precede the
  clauses. A clause may expand into a call to the same macro at another
  arity. Calling at an unprovided arity is a compile error.

## 5. Memory model and mode inference (v0)

Modes are inferred after typed ANF. Top-level definitions can carry mode hints.

| Mode | Meaning | ocaml backend | OxCaml backend |
|------|---------|------------|------------------------|
| `Local` | value does not escape its region | comment + report | real `@ local` params, `local_` binders, `stack_` allocations |
| `Owned` | single-owner candidate | comment + report | comment only — `unique_` has no expression syntax in OxCaml 5.4 |
| `Shared` | everything else | ordinary GC heap | ordinary GC heap |

v0 rules (escape analysis after inference, over the typed AST):

- A binding is **`Shared`** if it: is returned from a public `defn`;
  stored into an `atom` or a collection that escapes; captured by a
  closure that escapes; or passed across a module boundary into an
  escaping position.
- A binding is **`Local`** if it is consumed entirely inside its lexical
  scope (never returned, captured, stored, or escaping via an aggregate).
- A binding is **`Owned`** when it is not `Local` but has a single
  threaded reference — the classic candidate for in-place update / early
  reuse.
- Inference is intra-file in v0; cross-module calls conservatively assume
  arguments and results may escape.

`lg modes <file.lg>` reports aggregate counts and percentages.
Ordinary OCaml emission includes mode comments. OxCaml rechecks
the emitted local annotations. `Owned` alone does not guarantee
deterministic destruction or permit mutation. Builder lowering
checks the update chain separately.

## 6. Emission contract

`lg emit` writes one self-contained `.ml` file:

1. Header `(* generated by lg — do not edit *)`.
2. An embedded **`Lg_rt` prelude module** — printers and small helpers
   (`str`, `print`, `println`, `pr-str`, `str/escaped`, `dyn` +
   box/unbox, `gensym` counter). Collections are **not** reimplemented
   here; they come from `Clj_core`.
3. One OCaml `module X = struct … end` per lg module, in dependency
   order, with `let` bindings in file order.

Name mapping:

- lg locals and parameters are renamed with a fresh **`__N` suffix**
  (`n__1`, `x__7`) so Clojure-legal identifiers never collide with OCaml
  keywords or each other after macro expansion; macro-introduced bindings
  carry `__hN` (§4).
- `alias/f` → `Alias.f`; `/` inside a symbol maps to the module path.

`lg build` compiles the emitted file with
`ocamlfind ocamlopt -package clj-core,rrbvec -linkpkg` (native; falls
back to `ocamlc` for byte). `lg check` runs the front half only
(read → expand → infer → typed ANF → modes) for fast error reporting.

**Evaluation order.** `src/anf.ml` names computed strict operands with
typed let bindings in source order before escape analysis. Each branch,
function, handler and lazy body owns its bindings. A final update used
once can stay in a recursive call or an update chain when later operands
are values. This lets the backend recognize builder paths without
reordering effects. The Lean model consumes the pre-normalization AST.

**Incremental compile.** Native `lg build` emits one bare OCaml unit per
lg module — `Lg_rt` once, then each module as `<ocaml_name>.ml` — under
`<exe-dir>/.lg-obj`. A unit's stamp is `hash(unit name + emitted source + dependency
unit hashes)`, so a module rebuilds only when its own emitted code or a
transitive dependency changed (source locations are part of the emitted code), and the
runtime unit is compiled once per project. Cross-module references
(`Test.f`) resolve to the dependency's `.cmi`; link order follows the
topological module order. Units are ascription-annotated where a bare
compilation unit would reject the weak type variables a module struct
tolerates (`(atom (Map.of_list []))`). The melange backend still emits a
single merged file into the `melange.emit` workspace.

**Global object cache.** On top of per-project `.lg-obj`, every unit and
the final link are content-addressed under `~/.lg/cache/<key>`:
key = `hash(unit name + emitted source + dep unit hashes) + ocaml<comp> -version +
compiler mode`, and the link key additionally binds the package list and
link flags. When the keyed executable exists, compare its digest with
that of the output before skipping the copy. An output directory can hold
many executables and each output can alternate between bytecode and native
builds. A cache hit copies `.cmi`/`.cmo|.cmx`/`.o`/`.ml` into
`.lg-obj` (or the finished binary into place) and marks the unit fresh,
so `lg_rt` and unchanged units never recompile across projects — a cold
build with a warm cache is just file copies. Stores are atomic
(`tmp dir` + `rename`, so concurrent builds of the same key race
safely). The `.lg-obj` stamp still records `unit-hash + toolchain`, so a
restored unit is validated by the same staleness check as a locally
compiled one — the stamp and cache can never disagree about which
content produced an artifact. Measured on an M-series (test/core.lg,
native): true cold compile ~0.35s, cache-hit cold ~85ms, warm no-op
~30-90ms; `--byte` hello ~50ms cold-hit, ~30ms warm. The `lg repl`
session file builds `--byte`, so per-line latency is ~50ms.

**Source map (`#` line directives).** Emitted OCaml interleaves
`# <line> "<file>"` directives at every expression whose source line
advances (one per .lg line, deduped, including inside nested forms —
a directive is legal anywhere it starts a line). ocamlc/ocamlopt then
attribute type errors and warnings to the .lg line that produced the
code — e.g. a slipped-past-infer type error inside
`(println (str "ident " 7))` reports `File "test/core.lg", line 80`,
not a line number in a 400-line emitted file. This is the debugging
half of compilable-by-construction: on the rare emit-level leak the
compiler's own diagnostics still speak lg locations. Granularity is
per source line because every emitted top-level form is a single
line; finer positioning needs multi-line emission (not worth it —
the containing form's line is already the useful answer).

**Exceptions (`try`/`throw`).** `(try body… (catch e h…) (finally f…))`
is inferred like a branch join — body and handler join via
`join_branches` (option-widening included), finally is inferred for
effects and its value dropped. Emit uses `Fun.protect` for finally
(OCaml has no `finally` keyword; `Fun.protect` runs the cleanup on
success and exception alike, which is exactly finally semantics) and
a plain `try…with` for catch, nested inside it when both appear.
`e` binds an opaque `exn` handle (`TCon "exn"`, same spelling the
cmi reader produces for `Stdlib.exn` — so `ocaml.*` raises and lg
`throw` share one type). `(exn s)` is `Stdlib.Failure s`,
`exn-message` is `Printexc.to_string`, `throw` is `raise`.
Constructor-pattern catches (`(catch (Not_found) h)`) are deferred —
MVP binds the whole handle; discriminating on it is a v0.2 item.

## 7. Emit → `Clj_core.*` mapping

| lg form | emitted OCaml |
|---|---|
| `[a b c]` | `Clj_core.Vec.of_list [a; b; c]` |
| `(vector …)` / `conj` | `Clj_core.Vec.of_list` / `Clj_core.Vec.conj` |
| `{:k v}` | `Clj_core.Map.of_list [(Keyword.kw ":k", v); …]` |
| `#{…}` | `Clj_core.Set.of_list […]` |
| `(list …)` / `'( … )` | `Clj_core.List.of_list […]` / quoted list literal |
| `:name` | `Clj_core.Keyword.keyword "name"` (`"ns" "name"` when namespaced) |
| `sym` quoted | `Clj_core.Symbol.symbol "name"` |
| `map`/`filter`/`reduce`/`into` etc. | `Clj_core.Vec.map` / `Map`/`Set`/`Seq` counterparts — same names and argument order as `clojure.core` |
| `atom`/`deref`/`reset!`/`swap!` | `Clj_core.Atom.*` |
| `str`/`print`/`println`/`pr-str` | `Lg_rt.str` / `Lg_rt.print` / `Lg_rt.println` / `Lg_rt.pr_str` |
| string lib: `subs` `split` `join` `trim` `triml` `trimr` `upper-case` `lower-case` `blank?` `includes?` `starts-with?` `ends-with?` `replace` | `String.*` / `Lg_rt` literal-string helpers — portable on every backend |
| io/system: `slurp` `spit` `read-line` `argv` `env` `file-exists?` `sh` `now-ms` | native: inline channels/`Sys`/`Unix`; melange: `Lg_node` lazy Node probes; wasm: `env`/`file-exists?` work, `now-ms`/`argv` degraded |
| regex-lite: `re-find` `re-matches` `re-seq` `re-split` `re-replace` | `Str.*` on native, `Js.Re`/`Js.String` on melange; `re-*` take the pattern first, subject second |
| wasm (`--backend=wasm`) | `ocamlc` bytecode → `wasm_of_ocaml compile` → `<exe>.js` + `<exe>.assets/` |
| heterogeneous literal | `Lg_rt.dyn` boxed value + checked `EUnbox` projections |
| `alias/f a b` | `Alias.f a b` (cross-module call) |
| `if`/`let`/`fn`/`do` | OCaml `if`/`let`/`fun`/sequencing, locals `__N`-renamed |

Rules: the emitter must produce `Clj_core.*` calls for all Clojure data
structures — never hand-rolled collections, never vendored copies, never
`Obj.magic`. `Lg_rt` holds only what `Clj_core` does not provide.

## 8. Done in v1

- **Multi-arity `defn`** — `(defn f ([x] …) ([x y] …))` dispatched on
  arity; arities emit as a `let rec .. and ..` group so they can call
  each other.
- **Multi-arity `defmacro`** — `(defmacro m ([x] …) ([x y] …))` with
  arity dispatch on expansion; clauses are independent bodies.
- **Destructuring** — sequential `[a [b c]]` and map
  `{:keys [..] :strs [..] :as s :or {..}}` / `{sym :kw}` / `{sym "s"}`
  binding forms in `let`/`fn`/`defn`; nested and `any`-valued patterns
  unbox recursively.
- **`match` special form** — literal/quoted/vector/map/`Some`/`None`
  patterns on typed and `any` scrutinees; clauses with `any` results
  widen the match result to `any` and concrete branches deep-box.

## 9. Design decisions (v1+)

- **No `defprotocol`, no `defmulti`.** Static polymorphism goes through
  OCaml modules/functors (free, fully checked); open dispatch on `any`
  goes through `match` dyn-tag arms. A dedicated dyn-dispatch sugar can
  be added later without taking on Clojure protocol semantics.
- **Modular implicits — as a compiler feature, not an OCaml dependency.**
  OCaml mainline (and OxCaml) has no modular implicits. lg can implement
  implicit *parameters* itself: declare implicit args, resolve them at
  call sites by type from the lexical scope, and elaborate to ordinary
  OCaml argument passing (Haskell/Scala-style dictionary passing). That
  is the intended v2 route for protocol-like abstraction.
- **No `try`/`catch`/`throw`.** Error channels are typed: `option` for
  maybe-absent values (`Some`/`None`, `if-let`, `when-let`, `match`) —
  and `Result`-style data when a reason must travel. OCaml exceptions
  still surface for runtime-checked contract failures (`^T` unboxes,
  missing-key `update` (the 4-arg `(update m k f default)` inserts
  `default` instead of failing), `contains?` on a non-coll): those
  are bugs, not control flow, and they stay uncatchable from lg.
- **Keep `dyn` confined.** Explicit annotations, heterogeneous data and
  unresolved representation-sensitive uses can introduce `any`. The
  compiler checks dynamic conversions recursively. `--strict` requires
  an annotation for heterogeneous literals.

## 10. v2 shipped

All of docs/v2.md landed (detail lives there):

- **`.lgi` interface files** — mli-style sidecars: mode signatures
  (`:escapes`), export control (listed = public, `(private n)` = explicitly
  hidden), `defvariant`/`extern-type`/`ffi`/`implicit` declarations, and
  interface-only module consumption for check/modes. Variant ctors listed
  in a `.lgi` are callable and `match`-able from consumers (qualified
  `ns/ctor` patterns resolve against the ctor's emitting module).
  `lg lgi` merges with the existing file — hand-written entries win,
  `(private n)` entries survive regeneration; `--all` covers the whole
  require closure. Macros cannot be expressed in `.lgi` (they need the
  module's source at expansion time).
- **Implicit parameters** — `^:implicit`/`^{:implicit T}` trailing
  params resolved by type at call sites and elaborated to ordinary
  OCaml arguments; `(:require [ns :implicits true])` merges a module's
  implicit defs; `.lgi` `(implicit …)` entries carry them across files.
- **FBIP builder lowering** — provably single-use collection literals
  (unique-owner chains of conj/assoc/dissoc/pop/update/into/disj) emit
  `Lg_rt` growable builders + one freeze instead of persistent copies.
  A self-recursive `(fn go [i acc] …)` whose collection param is only
  ever (a) the root of an update chain in every self-call's p-position
  or (b) a bare result also runs as a mutable builder: the `let rec`'s
  param is the builder, self-calls mutate in place, results freeze, and
  the fn value is a wrapper lambda converting the caller's collection —
  invisible outside the fn. Requires the param's collection type to be
  fully concrete with no escapes: closures capturing
  the param, other-arg occurrences, scrutinee/condition uses all fall
  back to the persistent path. ~2.2x measured on a 5M conj loop.
- **OxCaml emit** — `--backend=oxcaml` is verified end-to-end against a
  real OxCaml (flambda2) switch (test/oxcaml_smoke.sh — OCaml
  5.4.0+ox). The lowering, in three tiers. Tier 1: `(param @ local)` on
  params whose uses stay in borrow-safe positions (arithmetic, seq
  strict-consumers, other `local_` params, self-recursion); functions
  referenced as values are never annotated (higher-order callees expect
  global-param callbacks). Tier 2: `let x @ local` on binders whose
  every use is a borrow — strict consumers (`count`/`nth`/`keys`/`dorun`
  …) select `Seq.*_local`/`Vec.*` variants by argument mode, and lazy
  producers (`map`/`filter`/`take`/`rest` …) pick their `*_local`
  twins when the call's own mode is Local, so a `count` of a filtered
  vec allocates nothing on the heap. Tier 3: `stack_` on direct
  allocation sites only (list/vec/map/set literals, tuples, `Some`,
  cons). Memoizers (`distinct`/`cycle`), forced realizers
  (`into`/`merge`/`split-at`/`zipmap`/`frequencies`/`group-by`), and
  structure-sharers (`Vec.take`/`slice`/`split_*`) keep Shared by
  design. `unique_` has no expression syntax in OxCaml 5.4 and
  persistent collections are aliased not unique. Tiers 2+3 require the
  clj-core/rrbvec `ox` branches (`@ local` params on non-retaining
  readers + `Seq.*_local` twins); `test/oxlocal.lg` exercises the full
  chain.

  Measured (bench/stacklit.lg — 1M-iteration loop allocating a 3-element
  vec literal and strict-reading it via `count`/`reduce`, plus an FBIP
  conj-chain probe in bench/fbip_ocaml.ml; minor-GC counts via
  OCAMLRUNPARAM/Gc.quick_stat, wall = best-of-3):

  | scenario | ocaml 5.5 | oxcaml 5.4 | OCaml baseline | delta |
  |---|---|---|---|---|
  | minor words allocated | 54.0M | 37.0M | 54.0M | **−31%** |
  | minor collections | 206 | 35 | 206 | **−83%** |
  | wall time | 0.040s | 0.044s | 0.038s | +10% |
  | conj chain, 5M (s) | — | — | persistent 0.128 / builder 0.075 | **1.7x headroom** |

  Honest reading: `stack_`/`@ local` cuts minor-heap allocation by a
  third on the literal-heavy path (~17 words/iter: cons spine + vec
  header stay on the region) and minor collections drop 6x, but wall
  time is flat-to-slightly-worse — the win is GC pressure, not speed.
  The remaining 37M words are the per-iteration callback closure,
  which must stay global (clj-core `_local` signatures take global
  callbacks so ordinary fns like `(+)` keep working). FBIP/transient
  builders have ~1.7x headroom on pure conj chains — now exploited by
  both the owned-spine lowering and the self-recursive accumulator
  transform (measured ~2.2x on a 5M lg conj loop); `unique_` would add
  nothing there.
- **`--strict`** — heterogeneous literals require `^any`-family
  annotation.
- **Named `fn` self-recursion, `case`, `defrecord` (map-backed ctor +
  predicate), `map?`, `& rest` varargs, `cond`/`->`/`->>`** — covered
  by test/loopcase.lg et al. `(fn f [x] … (f …))` binds `f` to itself
  and emits `let rec`; `loop`/`recur` was deliberately dropped (named
  `fn` covers it; OCaml TCO is native).

Deferred: nominal `TCon` record types (defrecord stays map-backed) and
`unique_` lowering (no expression syntax in OxCaml 5.4). The clj-core
borrow-annotation pass is done on the `ox` branches (`@ local` params on
non-retaining readers plus `*_local` twins for element-returning ops);
those branches also strip `melange`/`js_of_ocaml` stanzas. Two hard
walls remain by design: `'a Seq.t` thunks are global (no local-element
seq producers) and Map/Set store a global `cmp` (element-level ops stay
global; `Map.to_list_local`/`Set.to_list_local` are the only twins).

## 11. Standard library + semantic notes

- **`lib/test.lg`** — clojure.test in lg: `deftest`/`is`/`testing`/`are`/
  `run-tests`. Registry is annotated `atom`s (`^(atom (vec symbol))` for
  order, `^(atom (map symbol (fn [] unit)))` for cases). No exceptions:
  `is` records `FAIL <name>: <form>` via macro-time `str` of the form.
- **`lib/qc.lg`** — property-based testing. A generator is
  `(tuple (fn [int] (tuple a int)) (fn [a] (seq a)))`: `sample` maps a
  seed to a value plus next seed, `shrinks` enumerates smaller
  candidates. `gen-int`/`gen-bool`/`gen-elem`/`gen-string`/`gen-vec`/
  `gen-list`/`gen-map` build values; `for-all` runs n trials over a
  fixed-seed splittable LCG (deterministic output — golden-testable),
  `for-all2` covers two-generator properties, `shrink-min` walks the
  shrink candidates greedily to a minimal counterexample.
- **`seq` is the universal collection interface.** `TSeq` unifies with
  `TList`/`TVec`/`TSet`/`TMap` in both directions; the emitter realizes
  the conversion (`Seq.of_vec`/`of_list`/`of_set`/`of_map` and
  `Seq.to_list` + re-collection), element-wise when the element type
  also crosses a boundary. The instantiated call signature preserves
  explicit `any` slots, so each call uses just that signature to select
  conversions. Polymorphic identity on a vector or lazy sequence does
  not copy or traverse the collection. Function adapters are emitted
  only when a parameter or result needs conversion.
- **The `DMap` payload is a flat `(dyn, dyn) Clj_core.Map.t`
  everywhere** — literals, `assoc`/`conj`/`merge`, conversions, and
  builder freeze all produce flat maps. Only the `get-in`/`assoc-in`/
  `update-in`/`select-keys` family, which walks clj-core's
  `(k, (k, v) Map.nest)` representation, converts at that boundary via
  `Lg_rt.nest_of_flat`/`flat_of_nest` (or the keyword-keyed
  `nest_map_of_dyn_map`/`dyn_map_of_nest_map` pair).
- **`any` is absorbing in unification** (`seal` in typ.ml): when `any`
  meets a composite, every free variable the composite still exposes is
  bound to `any` — a dyn value promises nothing, so sibling positions
  sharing the variable cannot claim a concrete type the emitted object
  does not have.
- **Open collection updates.** If the destination of `assoc` or `conj`
  is still unknown when a function is generalized, the compiler selects
  runtime dispatch through `Lg_rt.dyn_assoc` or `Lg_rt.dyn_conj`. Direct
  operations on an explicitly dynamic collection have their own contracts
  in `test/gen_collmatrix.py`. The map operations `update`, `merge` and
  `select-keys` can unwrap dynamic inputs through `as_map`.
- **Map `conj` entries:** `(k, v)` tuples (fully typed — key/value unify
  element-wise), `[k v]` pairs from any seqable — vec, list, seq or
  `any` — destructured at runtime, or a whole map (`conj m m2` merges,
  key/value types unify with the destination's).
- **Predicates.** Tag predicates (`int?` … `coll?`, `unit?`, `some?`,
  `none?`, `fn?`) dispatch on the `Lg_rt.dyn` tag for `any` scrutinees
  and constant-fold statically. `fn?` is always `false` — functions are
  never boxed. Numeric preds (`zero?` … `odd?`) unbox `any` via
  `as_int`/`as_float`.
- **`=`/`not=` are structural.** They dispatch on the operand's static
  type — `Clj_core.Vec.equal`/`Map.equal`/`Set.equal` for collections
  (polymorphic `=` would hit the compare fn carried inside `Map.t` and
  crash), `Lg_rt.dyn_eq` for `dyn` payloads, `=` for scalars.
- **`juxt` returns `vec`.** Homogeneous when branch results unify,
  `vec<any>` otherwise (call-site emit boxes each branch result).
- **Builtin namespaces.** `lg.str`, `lg.io`, `lg.set` are virtual
  modules registered in the inferencer's builtin table with a
  name→namespace side map (`builtin_ns`); `(:require [lg.str :as s])`
  resolves the alias without a file lookup and `s/name` hits the
  builtin's type. Bare names of moved functions are *not* bound —
  `(join …)` is E102 with a `did you mean` hint, so namespaces are
  enforced at compile time, not by convention. Fully-qualified
  `lg.str/join` also resolves. Emit munging is unchanged: the same
  `EBuiltin` node carries the name through.
- **Shared primitive contracts.** `src/primitive.ml` defines signatures,
  overloads and implementations for the non-regex string functions and
  predicates. Inference checks direct calls and callback signatures.
  Emission selects a typed implementation for both forms. A constant
  predicate still takes an argument, so a side effect cannot disappear.
- **Derived operations.** Dune embeds `lib/core.lg` alongside the runtime.
  Its forms are parsed once. Inference instantiates each body in an
  isolated library scope with argument hints, preserving concrete
  collection types. Only the used functions appear in emitted programs.
  Grouping prepends to each list and reverses each bucket once.
- **Seqable builtins take any collection.** `zipmap`, `sort`, `concat`,
  `apply`, `into`, `mapv`-family unify on the *element* type via
  `with_coll`, and emit listifies with `as_list`.
- **Nested-map + lookup parity with Clojure** (checked in
  `test/parity.lg`):
  - `get-in` returns `(opt any)` — 2-ary `None` on missing path or
    leaf intermediate; 3-ary returns the default instead. Empty path
    returns the map itself.
  - `assoc-in` creates nested maps for missing intermediates and
    overwrites leaf intermediates (Clojure-identical); the input map is
    untouched (persistent). An empty path is a compile-time-rejected
    edge: `Map.assoc_in` raises `invalid_arg` (Clojure assoc's a nil
    key, which a keyword-path cannot express).
  - `update-in` applies `f` to the current value; on a missing final
    key the 4-ary default is used. 3-ary on a missing key fails loudly
    (`failwith`) — deliberate divergence from Clojure's `f nil`, since
    lg has no nil value to feed the callback.
  - `dissoc` on a missing key returns the map unchanged; multiple keys
    dissoc left-to-right.
  - `nth` 2-ary raises on out-of-bounds; 3-ary returns the default.
    The default must unify with the element type (static typing —
    Clojure's heterogeneous defaults are not expressible).
  - `update`/`get`/`nth`/`dissoc` mirror the same rules on flat maps.

## Invariants (do not break)

- No `Obj.magic` anywhere; heterogeneity uses the `Lg_rt.dyn` closed
  variant.
- Emitted data structures are `Clj_core.*` only.
- Vanilla OCaml emit is always a working path — OxCaml output is
  additive, never required.
- Mode inference is sound-by-construction: when in doubt, a binding is
  `Shared` (GC), never wrongly `Local`/`Owned`.
- Macro expansion never lets an introduced binding capture a user
  variable (`__hN` + mark table).


## 12. Lazy sequences (M3)

Sequence-producing builtins return `(seq T)` = `'a Clj_core.Seq.t` and
transform lazily; realization happens at `vec`/`set`/`into`/`doall`/
`dorun`/`count`/`reduce`/`first`/`next`/`rest`/`nth`/`str`/`println`.
`cons` accepts any collection and returns `seq`. `(seq c)` returns
`option` — `None` on empty, matching Clojure. Element types cross the
`any` boundary with `Clj_core.Seq.map` box/unbox adapters at emit time.

`uncons` calls `Clj_core.Seq.uncons` once. A stateful host sequence
advances on each pull. `with-open` lowers to one binding and a
`try/finally` around its body. The explicit closer makes this
independent of GC timing. The ordered merge in `lib/stream.lg` keeps
the unchosen head with `cons` and delays recursion with `lazy-seq`.


## 13. Variants and declare (M4)

`defvariant` declares an OCaml variant type: fields are `[name type]`
vectors, type parameters share `ty_of_form` bindings across ctors, and
ctors register as global functions (or constants for 0 fields). `match`
gains ctor patterns `(ctor p...)` compiled to real OCaml matches via the
`EVariant` IR node. `(declare n)` registers a monomorphic forward
signature. In modules with declarations, inference assigns functions
to the first run at or after their original run where all dependencies
are in scope. The assignment only moves forward and reaches a fixed
point. A value initializer or effect that needs a later binding fails
during checking. Native and Lean emission use the same ordered tops.
Only strongly connected groups use mutual recursion.

## 14. Diagnostics (M5)

`src/err.ml` renders Elm-style blocks: `error[Ecode]` + `--> loc` +
source line + caret span + `=` hints. Every legacy `Type_error` /
`Compile_error` path renders through it as E100, so old errors get
snippets for free. `Typ.unify` reports E101, unresolved symbols E102
with Levenshtein "did you mean" suggestions over env+globals+builtins,
reader errors E201. `infer_match` records pattern coverage per scrutinee
and warns W401 (variant ctors missing), W402 (option/bool partial) when
there is no `_` or catch-all binder.


## 15. Tooling (M6)

`src/fmt.ml` canonicalizes forms: flat under 90 columns, else vertical
layout. Fidelity is preserved: the reader's `~preserve` mode (fmt only)
reifies `#_`/`#?`/`#?@` as pseudo-lists headed by `"#_"`/`"#?"`/`"#?@"`
symbols so discarded forms and all reader-conditional branches survive;
`;` comments are collected by a string/char-aware scanner and re-attached
to forms by source line (leading, first-line trailing, last-line
trailing, or injected inside a multi-line span at the last line's
indent); blank lines between top-level forms are kept. `lg repl` keeps a session buffer of def forms
and evaluates expressions by appending `(println <expr>)` and rebuilding
— ~1s per line, real compiled semantics. `src/lsp.ml` is a stdio
JSON-RPC server with a hand-rolled field extractor (no JSON dep):
hover walks the typed IR (`tops` + `effects`) for the nearest expr on
the line and shows `string_of_ty`; definition maps the token at point to
top-level `tdef` locations; didOpen/didChange publish E1xx/E201
diagnostics; completion offers builtins, module tops, variant ctors,
and require-alias members (degrading to builtins on a file with
errors).


## 16. Packages, init, doc, release (M7)

`lg.edn` parses with the lg reader (edn maps are lg maps). `Pkg.find_manifest`
walks up from the source file; `:path` deps add the dir as a module
root, `:git` deps clone to `.lg/deps/<name>` with optional `:sha`
checkout; `lg deps` resolves and writes `lg.lock`. `lg init` scaffolds a
project. `lg doc files...` generates an odoc-style static HTML API
site (default `docs/api/`): index.html + one page per module —
signatures, defvariant constructors with field types, docstrings
(`(defn f "doc" [x] ..)` / `(def x "doc" v)` / `(defvariant t "doc" ..)`
are captured by the reader), `ns/name` cross-links, and a sidebar
module tree. An `.lgi` gates which entries render; `.lgi` entries
also carry docstrings — `(def n sig "doc")` on any entry and
`(macro n sig "doc")` for `defmacro` exports (macros are doc-only
entries, never value exports, and `lg lgi --check` skips them while
alpha-normalizing tyvars in its signature-drift compare). Rendering
alpha-normalizes scheme tyvars ('a713 -> 'a). `--tutorials <dir>`
renders `<dir>/*.md` files as tutorial pages (sidebar section +
index listing, ordered by filename) via a dependency-free
md-to-html renderer. `--format=md`
keeps the old stdout markdown. `lg version` reports
the embedded version. `tools/release.sh` + `.github/workflows/release.yml`
build os/arch tarballs on `v*` tags.

## 17. OCaml interop (`ocaml.*` requires)

`src/ocaml_sig.ml` reads installed `.cmi` files so any OCaml module or
findlib package is callable directly from lg (native + oxcaml backends
only — melange/wasm reject `ocaml.*` requires with E100).

Require forms in `(:require ...)`:

- `[ocaml.Mod :as m]` / `[ocaml.Mod.Sub :as m]` — bind alias `m` to the
  module path; `m/f` calls compile to `Mod.f` / `Mod.Sub.f`.
- `[ocaml.Mod :refer [f g]]` — also imports bare `f`, `g` names.
- `[ocaml.pkg/name]` — package registration only: `ocamlfind query` the
  package for its cmi dirs and add it to the `-package`/`-linkpkg` line.
  Required before requiring a package's modules when the package is not
  on the default cmi path (e.g. `[ocaml.pkg/eio]` then
  `[ocaml.Eio.Fiber :as fiber]`). A module require that resolves through
  a findlib package (`ocaml.Eio_main`) also adds that package to the
  link line automatically.

Cmi resolution (`cmi_candidates` + `find_cmi`) covers: flat `<path>.cmi`,
`<last-seg>.cmi`, wrapped stdlib `stdlib__X.cmi`, findlib subdir
`<pkg>/<pkg>.cmi`, dune-wrapped `pkg__Mod.cmi`, longest-prefix fallback to
`ocamlfind query <first-seg>`, then `walk_submodules` descends remaining
segments through `Sig_module` decls, following `Mty_alias` into the
aliased unit's cmi.

Calls: `m/f` resolves the alias to a real OCaml path (kept on `EGlobal`,
so emit prints the qualified name verbatim — no `Stdlib.` prefixing).
`lookup` returns `(param types, labels, result, is_ctor)`; labels are
`ONo | OLbl s | OOpt s` from the arrow decomposition. Trailing `:kw v`
call-site pairs match `OLbl`/`OOpt` params by name — unknown or duplicate
labels and missing required `~lbl`s are E100/E102 compile errors.
Positional args are arity-checked against `ONo` params; a trailing
`unit` param synthesizes `()` so `(m/f)` calls a `unit -> t` correctly.
Under-application returns the remaining `TFun` (partial application).
Constructors (`is_ctor`, incl. `m/Ctor` for multi-seg paths) emit
`Mod.Ctor` calls with an exact field count.

Types: `ty_of_te` maps `Types.type_expr` onto lg's `ty` (int/float/bool/
string/char/unit/list/option/array/seq/result/ref/tuple/fn/tvar).
Unknown type constructors (`Str.regexp`, `Eio.Stdenv.t`) become opaque
`TCon` handles: bare Pident names inside a cmi are qualified with the
owning unit (`regexp` -> `Str.regexp`) so they unify by name and emit
verbatim. Dune-wrapped spellings are canonicalized to the flat unit —
`Eio__core__.Switch.t` and `Eio__core__Switch.t` unify as one type, so
a handle produced through an alias path feeds back into the same
library. Values may be held and passed back to the same library. Type
forms with no lg equivalent at all (objects, polymorphic variants,
first-class modules) raise `Unsupported` -> `type not expressible in lg`.
Mode analysis treats every `EOCamlCall` argument as escaping — cmi
signatures carry no borrow metadata.

**Record labels** are projections, not `Sig_value` functions, so the
value/ctor lookup misses and `lookup_label` scans `Type_record`
declarations instead: `(x/lbl r)` emits `r.lbl` (AST `EOcamlGet`);
unapplied it is `(fun r -> r.lbl)` for HOF use. Mutation (`r.lbl <- v`)
is intentionally not surfaced — OCaml records are conventionally
immutable. With projection expressible, record->map conversion is
manual: `(hash-map :contents (std/contents r) ...)`.

## 18. Incremental compilation

`lg build` caches per-module OCaml artifacts so unchanged sources are
never recompiled.

- **Granularity.** One OCaml compilation unit per lg module (plus the
  `Lg_rt` runtime unit). Object files land in `<exe-dir>/.lg-obj/` —
  scoped to the executable's output directory, so different build
  destinations keep independent caches.
- **Invalidation.** Each unit has a stamp file recording a content
  hash: `Digest(emitted source + hashes of its lg :require deps)`.
  A unit is rebuilt only when its own emitted source or any direct
  dep's hash changed — mtimes and comment-only edits do not rebuild.
  Dep changes propagate: rebuilding module M restamps M and its
  downstream units get recompiled on the next build.
- **Toolchain split.** Stamps are per (unit, toolchain):
  `<unit>.ocamlc.stamp` vs `<unit>.ocamlopt.stamp`, so `--byte` and
  native artifacts never mask each other's staleness (a shared stamp
  previously let a byte build link a stale .cmo written by an earlier
  native-source revision).
- **Speed.** Single-module cold builds are dominated by the OCaml
  toolchain (lg frontend <10ms on `test/` programs); warm rebuilds
  with no source change are a hash check + relink (~0.1s). `--byte`
  compiles units with ocamlc — ~3x faster cold, ~5x faster relink —
  for the dev loop; ocamlopt stays the default for shipped binaries.
  `test.sh`'s bench lane asserts cold/warm build times stay within
  order-of-magnitude bounds (`LG_BENCH_*_MS`).

## 19. Dyn boxing audit + profiling

**Audit (2026-10-10, counted constructor applications in emitted .ml
program bodies):** `dyn` boxing happens only where `conv` meets an
`any`-typed slot — heterogeneous collection literals, `map dyn dyn`,
fn params inferred dyn, and explicit `^any` signatures. Fully-typed
programs box nothing: `examples/markdown.lg` and `test/lispi.lg` emit
zero `DInt`/`DVec`/`DMap`/`DOpt` applications in the program body;
`test/varargs.lg` emits 1; `test/polydyn.lg` (a deliberate dyn-semantics
test) emits 22, all in `DMap`/`DInt` coll literals. The dyn type and its
~30 helpers are a fixed ~350-line runtime prelude compiled once into
`.lg-obj/lg_rt.*` — never duplicated per unit. No further reduction is
warranted: boxing is already pay-as-you-go at declared `any` boundaries.

**Profiling.** lg binaries are plain ocamlopt output — stock OCaml
profilers apply, no lg-specific tooling needed:

- GC pressure: `OCAMLRUNPARAM='v=0x400' ./prog` prints major/minor
  stats at exit; `Gc.quick_stat` is what bench/ uses for allocation
  numbers.
- macOS: `sample ./prog 5` for a quick stack sample, or Instruments
  Time Profiler on the binary.
- Linux: `perf record ./prog && perf report`; DWARF backtraces need
  `-O2 -g` equivalents — lg emits `#line` directives so frames map
  back to .lg source lines.
- Byte builds (`--byte`) profile identically but skew hot paths
  toward interpreter dispatch — measure the native binary for real
  numbers.
