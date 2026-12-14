(* Measurement driver for the allocation benchmark suite. It is linked after
   the lg-emitted units by bench/run_alloc.sh, so Alloc_lg_workloads is the
   typed lg implementation while this file is the handwritten OCaml control. *)

type graph_state =
  (int, int) Clj_core.Map.t
  * (int, int Clj_core.Vec.t) Clj_core.Map.t
  * (int, int Clj_core.Set.t) Clj_core.Map.t

type scale =
  { vec_len : int
  ; vec_rounds : int
  ; chain_n : int
  ; nested_seed : int
  ; nested_rounds : int
  ; nested_buckets : int
  ; graph_seed_batches : int
  ; graph_seed_batch_size : int
  ; graph_tx_batches : int
  ; graph_tx_batch_size : int
  ; graph_query_rounds : int
  ; graph_index_rounds : int
  }

let default_scale =
  { vec_len = 128
  ; vec_rounds = 1_500
  ; chain_n = 500_000
  ; nested_seed = 256
  ; nested_rounds = 30_000
  ; nested_buckets = 64
  ; graph_seed_batches = 12
  ; graph_seed_batch_size = 48
  ; graph_tx_batches = 24
  ; graph_tx_batch_size = 48
  ; graph_query_rounds = 250
  ; graph_index_rounds = 5_000
  }

let quick_scale =
  { default_scale with
    vec_rounds = 300
  ; chain_n = 50_000
  ; nested_seed = 64
  ; nested_rounds = 4_000
  ; graph_tx_batches = 8
  ; graph_tx_batch_size = 24
  ; graph_query_rounds = 60
  ; graph_index_rounds = 800
  }

let graph_node_space = 4_096
let graph_label_count = 16

let ocaml_id_vec x = x
let ocaml_id_seq x = x

let ocaml_vec_id_direct v rounds =
  let rec go i acc =
    if i = rounds then acc
    else
      let w = ocaml_id_vec v in
      let idx = i mod Clj_core.Vec.count w in
      go (i + 1) (acc + Clj_core.Vec.count w + Clj_core.Vec.nth w idx)
  in
  go 0 0

let ocaml_seq_id_generic v rounds =
  let sv = ocaml_id_seq (Clj_core.Seq.of_vec v) in
  let rec go i acc =
    if i = rounds then acc
    else
      let w = ocaml_id_seq sv in
      let idx = i mod Clj_core.Seq.count w in
      go (i + 1) (acc + Clj_core.Seq.count w + Clj_core.Seq.nth w idx)
  in
  go 0 0

let vec_checksum v =
  Clj_core.Vec.count v
  + (match Clj_core.Vec.nth_opt v (Clj_core.Vec.count v - 1) with
     | Some x -> x
     | None -> 0)

let ocaml_fbip_chain n =
  let b = Lg_rt.vb_of_vec (Clj_core.Vec.of_list []) in
  for i = 0 to n - 1 do
    Lg_rt.vb_push b i
  done;
  vec_checksum (Lg_rt.vb_freeze b)

let ocaml_persistent_chain n =
  let rec go acc =
    if Clj_core.Vec.count acc < n then
      go (Clj_core.Vec.conj acc (Clj_core.Vec.count acc))
    else acc
  in
  vec_checksum (go (Clj_core.Vec.of_list []))

let nested_step m buckets i =
  let bucket = i mod buckets in
  let inner0 =
    match Clj_core.Map.get m bucket with
    | Some x -> x
    | None -> Clj_core.Map.of_list []
  in
  let inner = Clj_core.Map.assoc inner0 i (i + (i mod 7)) in
  Clj_core.Map.assoc m bucket inner

let seed_nested entries buckets =
  let rec go i m =
    if i = entries then m
    else go (i + 1) (nested_step m buckets i)
  in
  go 0 (Clj_core.Map.of_list [])

let ocaml_tx_counts rounds =
  let rec go i counts =
    if i = rounds then counts
    else
      let key = i mod 128 in
      let old = Clj_core.Map.get_or 0 counts key in
      go (i + 1) (Clj_core.Map.assoc counts key (old + 1))
  in
  Clj_core.Map.fold (fun sum _ v -> sum + v) 0 (go 0 (Clj_core.Map.empty ()))

let ocaml_nested_update_chain m0 rounds buckets =
  let rec go i m acc =
    if i = rounds then acc + Clj_core.Map.count m
    else
      let bucket = i mod buckets in
      let inner0 =
        match Clj_core.Map.get m bucket with
        | Some x -> x
        | None -> Clj_core.Map.of_list []
      in
      let inner = Clj_core.Map.assoc inner0 i (i + (i mod 7)) in
      let m2 = Clj_core.Map.assoc m bucket inner in
      go (i + 1) m2 (acc + Clj_core.Map.count inner + (i mod 3))
  in
  go 0 m0 0

let empty_graph () : graph_state =
  (Clj_core.Map.of_list [], Clj_core.Map.of_list [], Clj_core.Map.of_list [])

let graph_put_node ((nodes, edges, labels) : graph_state) id label : graph_state =
  let labels1 =
    match Clj_core.Map.get nodes id with
    | Some oldlabel ->
      if oldlabel = label then labels
      else
        (match Clj_core.Map.get labels oldlabel with
         | Some s -> Clj_core.Map.assoc labels oldlabel (Clj_core.Set.disj s id)
         | None -> labels)
    | None -> labels
  in
  let labels2 =
    let s0 =
      match Clj_core.Map.get labels1 label with
      | Some s -> s
      | None -> Clj_core.Set.of_list []
    in
    Clj_core.Map.assoc labels1 label (Clj_core.Set.conj s0 id)
  in
  (Clj_core.Map.assoc nodes id label, edges, labels2)

let graph_add_edge ((nodes, edges, labels) : graph_state) src dst : graph_state =
  let outs0 =
    match Clj_core.Map.get edges src with
    | Some v -> v
    | None -> Clj_core.Vec.of_list []
  in
  (nodes, Clj_core.Map.assoc edges src (Clj_core.Vec.conj outs0 dst), labels)

let graph_step st b j =
  let id = (b * 131 + j * 37) mod graph_node_space in
  let label = (id + (5 * b) + j) mod graph_label_count in
  let st1 = graph_put_node st id label in
  let dst = (id + 1 + (7 * j)) mod graph_node_space in
  if j mod 3 = 0 then graph_add_edge st1 id dst else st1

let graph_query_scan ((_, edges, labels) : graph_state) rounds =
  let rec go_label r l acc2 =
    if l = graph_label_count then acc2
    else
      let sn =
        match Clj_core.Map.get labels l with
        | Some s -> Clj_core.Set.count s
        | None -> 0
      in
      let en =
        match Clj_core.Map.get edges (l * 97) with
        | Some v -> Clj_core.Vec.count v
        | None -> 0
      in
      go_label r (l + 1) (acc2 + sn + (2 * en) + ((l * (r + 1)) mod 5))
  in
  let rec go_round r acc =
    if r = rounds then acc
    else go_round (r + 1) (acc + go_label r 0 0)
  in
  go_round 0 0

let graph_run st0 batches batch_size =
  let rec go_op b j stx =
    if j = batch_size then stx
    else go_op b (j + 1) (graph_step stx b j)
  in
  let rec go_batch b st acc =
    if b = batches then acc
    else
      let st2 = go_op b 0 st in
      let q = graph_query_scan st2 1 in
      let nodes, _, _ = st2 in
      go_batch (b + 1) st2 (acc + q + Clj_core.Map.count nodes)
  in
  go_batch 0 st0 0

let graph_index_updates st0 rounds =
  let rec go i st acc =
    if i = rounds then
      let nodes, _, _ = st in
      acc + Clj_core.Map.count nodes
    else
      let id = (i * 29) mod graph_node_space in
      let nodes, _, labels = st in
      let oldlabel =
        match Clj_core.Map.get nodes id with
        | Some x -> x
        | None -> 0
      in
      let newlabel = (oldlabel + 1 + (i mod 3)) mod graph_label_count in
      let st2 = graph_put_node st id newlabel in
      let sn =
        match Clj_core.Map.get labels newlabel with
        | Some s -> Clj_core.Set.count s
        | None -> 0
      in
      go (i + 1) st2 (acc + sn + (id mod 5))
  in
  go 0 st0 0

let build_graph batches batch_size =
  let rec build_op b j st =
    if j = batch_size then st
    else build_op b (j + 1) (graph_step st b j)
  in
  let rec build_batch b st =
    if b = batches then st
    else build_batch (b + 1) (build_op b 0 st)
  in
  build_batch 0 (empty_graph ())

type measurement =
  { checksum : int
  ; allocated_bytes : float
  ; minor_collections : int
  ; major_collections : int
  ; time_ms : float
  ; gc_stable : bool
  }

let allocated_bytes (minor0, promoted0, major0) (minor1, promoted1, major1) =
  let words = (minor1 -. minor0) +. (major1 -. major0) -. (promoted1 -. promoted0) in
  words *. float_of_int (Sys.word_size / 8)

let measure_once f =
  Gc.full_major ();
  Gc.minor ();
  let s0 = Gc.quick_stat () in
  let c0 = Gc.counters () in
  let t0 = Unix.gettimeofday () in
  let checksum = f () in
  let t1 = Unix.gettimeofday () in
  let c1 = Gc.counters () in
  let s1 = Gc.quick_stat () in
  { checksum
  ; allocated_bytes = allocated_bytes c0 c1
  ; minor_collections = s1.Gc.minor_collections - s0.Gc.minor_collections
  ; major_collections = s1.Gc.major_collections - s0.Gc.major_collections
  ; time_ms = (t1 -. t0) *. 1000.
  ; gc_stable = true
  }

let measure reps f =
  ignore (f ());
  let runs = Array.init reps (fun _ -> measure_once f) in
  let first = runs.(0) in
  let stable =
    Array.for_all
      (fun m ->
        m.allocated_bytes = first.allocated_bytes
        && m.minor_collections = first.minor_collections
        && m.major_collections = first.major_collections)
      runs
  in
  let best =
    Array.fold_left
      (fun best m -> if m.time_ms < best.time_ms then m else best)
      first runs
  in
  { best with gc_stable = stable }

type expected_checksums =
  { vec_id : int
  ; nested : int
  ; graph_tx : int
  ; graph_query : int
  ; graph_index : int
  }

type bench_case =
  { name : string
  ; ops : int
  ; lg_workload : unit -> int
  ; ocaml_workload : unit -> int
  ; expected : int
  }

let print_row case impl m =
  Printf.printf
    "%-22s %-5s checksum=%d ops=%d bytes=%.0f bytes/op=%.3f minor=%d major=%d time_ms=%.3f gc-stable=%b\n"
    case.name impl m.checksum case.ops m.allocated_bytes
    (m.allocated_bytes /. float_of_int case.ops)
    m.minor_collections m.major_collections m.time_ms m.gc_stable

let ratio a b = if b = 0. then 0. else a /. b

let () =
  let reps = ref 3 in
  let quick = ref false in
  Arg.parse
    [ ("--reps", Arg.Set_int reps, "<n> measured repetitions per implementation (default 3)")
    ; ("--quick", Arg.Set quick, "use smaller deterministic inputs for a smoke run")
    ]
    (fun _ -> raise (Arg.Bad "unexpected positional argument"))
    "usage: alloc_driver [--reps n] [--quick]";
  if !reps < 1 then (prerr_endline "--reps must be positive"; exit 2);
  let scale = if !quick then quick_scale else default_scale in
  let vec = Clj_core.Vec.init scale.vec_len (fun i -> (i * 31) mod 977) in
  let nested0 = seed_nested scale.nested_seed scale.nested_buckets in
  let graph0 = build_graph scale.graph_seed_batches scale.graph_seed_batch_size in
  let expected =
    if !quick then
      { vec_id = 180862
      ; nested = 131071
      ; graph_tx = 9504
      ; graph_query = 36240
      ; graph_index = 102701
      }
    else
      { vec_id = 922520
      ; nested = 7076704
      ; graph_tx = 36046
      ; graph_query = 151000
      ; graph_index = 2709044
      }
  in
  let cases =
    [ { name = "vec-id-direct"
      ; ops = scale.vec_rounds
      ; lg_workload = (fun () -> Alloc_lg_workloads.vec_id_direct vec scale.vec_rounds)
      ; ocaml_workload = (fun () -> ocaml_vec_id_direct vec scale.vec_rounds)
      ; expected = expected.vec_id
      }
    ; { name = "vec-id-generic"
      ; ops = scale.vec_rounds
      ; lg_workload = (fun () -> Alloc_lg_workloads.vec_id_generic vec scale.vec_rounds)
      ; ocaml_workload = (fun () -> ocaml_vec_id_direct vec scale.vec_rounds)
      ; expected = expected.vec_id
      }
    ; { name = "seq-id-generic"
      ; ops = scale.vec_rounds
      ; lg_workload = (fun () -> Alloc_lg_workloads.seq_id_generic vec scale.vec_rounds)
      ; ocaml_workload = (fun () -> ocaml_seq_id_generic vec scale.vec_rounds)
      ; expected = expected.vec_id
      }
    ; { name = "fbip-chain"
      ; ops = scale.chain_n
      ; lg_workload = (fun () -> Alloc_lg_workloads.fbip_chain scale.chain_n)
      ; ocaml_workload = (fun () -> ocaml_fbip_chain scale.chain_n)
      ; expected = (2 * scale.chain_n) - 1
      }
    ; { name = "persistent-chain"
      ; ops = scale.chain_n
      ; lg_workload = (fun () -> Alloc_lg_workloads.persistent_chain scale.chain_n)
      ; ocaml_workload = (fun () -> ocaml_persistent_chain scale.chain_n)
      ; expected = (2 * scale.chain_n) - 1
      }
    ; { name = "tx-counts"
      ; ops = scale.nested_rounds
      ; lg_workload = (fun () -> Alloc_lg_workloads.tx_counts scale.nested_rounds)
      ; ocaml_workload = (fun () -> ocaml_tx_counts scale.nested_rounds)
      ; expected = scale.nested_rounds
      }
    ; { name = "nested-map-updates"
      ; ops = scale.nested_rounds
      ; lg_workload =
          (fun () -> Alloc_lg_workloads.nested_update_chain nested0 scale.nested_rounds scale.nested_buckets)
      ; ocaml_workload =
          (fun () -> ocaml_nested_update_chain nested0 scale.nested_rounds scale.nested_buckets)
      ; expected = expected.nested
      }
    ; { name = "graph-tx-batched"
      ; ops = scale.graph_tx_batches * (scale.graph_tx_batch_size + graph_label_count)
      ; lg_workload =
          (fun () -> Alloc_lg_workloads.graph_run graph0 scale.graph_tx_batches scale.graph_tx_batch_size)
      ; ocaml_workload =
          (fun () -> graph_run graph0 scale.graph_tx_batches scale.graph_tx_batch_size)
      ; expected = expected.graph_tx
      }
    ; { name = "graph-query-scan"
      ; ops = scale.graph_query_rounds * graph_label_count
      ; lg_workload = (fun () -> Alloc_lg_workloads.graph_query_scan graph0 scale.graph_query_rounds)
      ; ocaml_workload = (fun () -> graph_query_scan graph0 scale.graph_query_rounds)
      ; expected = expected.graph_query
      }
    ; { name = "graph-index-updates"
      ; ops = scale.graph_index_rounds
      ; lg_workload = (fun () -> Alloc_lg_workloads.graph_index_updates graph0 scale.graph_index_rounds)
      ; ocaml_workload = (fun () -> graph_index_updates graph0 scale.graph_index_rounds)
      ; expected = expected.graph_index
      }
    ]
  in
  Printf.printf "alloc-bench-v1 reps=%d scale=%s word_bytes=%d\n" !reps
    (if !quick then "quick" else "default") (Sys.word_size / 8);
  let failures = ref 0 in
  List.iter
    (fun case ->
      let lg = measure !reps case.lg_workload in
      let ocaml = measure !reps case.ocaml_workload in
      print_row case "lg" lg;
      print_row case "ocaml" ocaml;
      Printf.printf
        "%-22s ratio bytes-lg/ocaml=%.3f time-lg/ocaml=%.3f minor-lg/ocaml=%.3f\n"
        (case.name ^ "-compare")
        (ratio lg.allocated_bytes ocaml.allocated_bytes)
        (ratio lg.time_ms ocaml.time_ms)
        (ratio (float_of_int lg.minor_collections) (float_of_int ocaml.minor_collections));
      let expected_ok = lg.checksum = case.expected && ocaml.checksum = case.expected in
      if lg.checksum <> ocaml.checksum || not expected_ok then begin
        incr failures;
        Printf.printf "%-22s CHECKSUM-FAIL lg=%d ocaml=%d expected=%d\n" case.name
          lg.checksum ocaml.checksum case.expected
      end else if not (lg.gc_stable && ocaml.gc_stable) then begin
        Printf.printf "%-22s GC-UNSTABLE lg=%b ocaml=%b\n" case.name lg.gc_stable ocaml.gc_stable
      end else
        Printf.printf "%-22s checksum-ok %d\n" case.name lg.checksum)
    cases;
  if !failures > 0 then (Printf.printf "result FAIL failures=%d\n" !failures; exit 1)
  else Printf.printf "result PASS cases=%d\n" (List.length cases)
