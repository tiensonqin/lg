(* lg runtime prelude — printers and small helpers.

   Data structures come from [Clj_core]; this file only carries what the
   emitter needs on top: `str`/`println`/`pr-str` printers per static type,
   list take/drop/range, string->char list, and numeric coercions. *)

let str_int = string_of_int
let str_float x =
  let s = Printf.sprintf "%g" x in
  s
let str_bool = string_of_bool
let str_char = String.make 1
let str_string s = s
let str_kw (k : Clj_core.Keyword.t) = Clj_core.Keyword.to_string k
let str_sym (s : Clj_core.Symbol.t) = Clj_core.Symbol.to_string s
let str_unit () = "()"

let str_list pr xs =
  "(" ^ String.concat " " (List.map pr xs) ^ ")"

let str_vec pr v =
  "[" ^ String.concat " " (List.map pr (Clj_core.Vec.to_list v)) ^ "]"

let str_seq pr s = str_list pr (Clj_core.Seq.to_list s)

let str_map kpr vpr m =
  let entries = List.of_seq (Clj_core.Map.seq m) in
  "{" ^ String.concat ", " (List.map (fun (k, v) -> kpr k ^ " " ^ vpr v) entries) ^ "}"

let str_set pr s =
  "#{" ^ String.concat " " (List.map pr (Clj_core.Set.to_list s)) ^ "}"

let str_opt pr = function Some x -> pr x | None -> "None"

(* seq on a dynamic collection — used for `seq` where the static type is
   known per call site; these are the fallbacks *)

let vec_to_list = Clj_core.Vec.to_list
let map_to_list m = List.of_seq (Clj_core.Map.seq m)
let set_to_list = Clj_core.Set.to_list

let string_chars s = List.init (String.length s) (String.get s)

let list_take n xs =
  let rec go acc n xs =
    if n <= 0 then List.rev acc
    else match xs with [] -> List.rev acc | x :: t -> go (x :: acc) (n - 1) t
  in
  go [] n xs

let list_drop n xs =
  let rec go n xs =
    if n <= 0 then xs else match xs with [] -> [] | _ :: t -> go (n - 1) t
  in
  go n xs

let range a b =
  if a >= b then [] else List.init (b - a) (fun i -> a + i)

(* ---- dyn: the closed variant behind `any` (^any) and heterogeneous
   literals. Values are boxed at literal/call boundaries and unboxed via
   `as_*` (which raise on a wrong tag — the TAny type is a dynamic
   boundary, not a claim). No Obj.magic anywhere. *)

type dyn =
  | DInt of int
  | DFloat of float
  | DBool of bool
  | DChar of char
  | DStr of string
  | DKw of Clj_core.Keyword.t
  | DSym of Clj_core.Symbol.t
  | DUnit
  | DOpt of dyn option
  | DList of dyn list
  | DVec of dyn Clj_core.Vec.t
  | DMap of (dyn, dyn) Clj_core.Map.t
  | DSet of dyn Clj_core.Set.t
  | DVariant of string * dyn list   (* boxed user defvariant value *)

let rec str_dyn = function
  | DInt i -> string_of_int i
  | DFloat x -> str_float x
  | DBool b -> string_of_bool b
  | DChar c -> String.make 1 c
  | DStr s -> s
  | DKw k -> Clj_core.Keyword.to_string k
  | DSym s -> Clj_core.Symbol.to_string s
  | DUnit -> "()"
  | DOpt (Some d) -> str_dyn d
  | DOpt None -> "None"
  | DList xs -> str_list str_dyn xs
  | DVec v -> str_vec str_dyn v
  | DMap m -> str_map str_dyn str_dyn m
  | DSet s -> str_set str_dyn s
  | DVariant (n, []) -> "#" ^ n
  | DVariant (n, fs) -> "#" ^ n ^ " (" ^ str_list str_dyn fs ^ ")"

let as_int = function DInt i -> i | _ -> invalid_arg "dyn: expected int"
let as_float = function DFloat x -> x | DInt i -> float_of_int i | _ -> invalid_arg "dyn: expected float"
let as_bool = function DBool b -> b | _ -> invalid_arg "dyn: expected bool"
let as_char = function DChar c -> c | _ -> invalid_arg "dyn: expected char"
let as_string = function DStr s -> s | _ -> invalid_arg "dyn: expected string"
let as_kw = function DKw k -> k | _ -> invalid_arg "dyn: expected keyword"
let as_sym = function DSym s -> s | _ -> invalid_arg "dyn: expected symbol"
let as_unit = function DUnit -> () | _ -> invalid_arg "dyn: expected unit"
let as_opt = function DOpt o -> o | _ -> invalid_arg "dyn: expected option"
let as_list = function DList xs -> xs | _ -> invalid_arg "dyn: expected list"
let as_vec = function DVec v -> v | _ -> invalid_arg "dyn: expected vec"
let as_name = function
  | DKw k -> Clj_core.Keyword.name k
  | DSym s -> Clj_core.Symbol.name s
  | DStr s -> s
  | _ -> invalid_arg "dyn: expected named value"

(* any seqable dyn viewed as a list of dyn elements; map entries come out
   as [k v] pair-vecs, leaves wrapped back into dyn *)
let dyn_to_list = function
  | DVec v -> Clj_core.Vec.to_list v
  | DList l -> l
  | DSet s -> Clj_core.Set.to_list s
  | DMap m ->
    List.map (fun (k, v) -> DVec (Clj_core.Vec.of_list [ k; v ]))
      (List.of_seq (Clj_core.Map.seq m))
  | DStr s -> List.map (fun c -> DChar c) (string_chars s)
  | _ -> []

(* any seqable dyn as a lazy seq of dyn elements — same element view as
   dyn_to_list but stays lazy *)
let dyn_to_seq = function
  | DVec v -> Clj_core.Seq.of_vec v
  | DList l -> Clj_core.Seq.of_list l
  | DSet s -> Clj_core.Seq.of_set s
  | DMap m ->
    Clj_core.Seq.map
      (fun (k, v) -> DVec (Clj_core.Vec.of_list [ k; v ]))
      (Clj_core.Seq.of_map m)
  | DStr s -> Clj_core.Seq.map (fun c -> DChar c) (Clj_core.Seq.of_string s)
  | _ -> Clj_core.Seq.empty

(* unbox a dyn into a lazy seq (target element type is `any`) *)
let as_seq = dyn_to_seq

(* values of a dyn-keyed map *)
let dyn_vals m = List.of_seq (Clj_core.Map.vals m)

(* conj on a dyn collection: keeps the collection's own tag *)
let dyn_conj c x =
  match c with
  | DVec v -> DVec (Clj_core.Vec.conj v x)
  | DList l -> DList (x :: l)
  | DSet s -> DSet (Clj_core.Set.conj s x)
  | DMap m ->
    (match x with
     | DVec pv when Clj_core.Vec.count pv = 2 ->
       DMap (Clj_core.Map.assoc m (Clj_core.Vec.nth pv 0) (Clj_core.Vec.nth pv 1))
     | DMap m2 -> DMap (Clj_core.Map.merge m m2)
     | _ -> invalid_arg "conj: map entry must be a pair")
  | _ -> invalid_arg "conj: not a collection"

(* assoc on a dyn collection: vec index must be a dyn int, map keys stay dyn *)
let dyn_assoc c k v =
  match c with
  | DVec vv ->
    (match k with
     | DInt i -> DVec (Clj_core.Vec.assoc vv i v)
     | _ -> invalid_arg "assoc: vec index must be int")
  | DMap m -> DMap (Clj_core.Map.assoc m k v)
  | _ -> invalid_arg "assoc: not a collection"

(* ordering on dyn scalars for min/max/sort on `any` sequences *)
let dyn_cmp a b =
  match a, b with
  | DInt x, DInt y -> compare x y
  | DFloat x, DFloat y -> compare x y
  | DInt x, DFloat y -> compare (float_of_int x) y
  | DFloat x, DInt y -> compare x (float_of_int y)
  | DChar x, DChar y -> compare x y
  | DStr x, DStr y -> compare x y
  | _ -> invalid_arg "dyn_cmp: incomparable"

let dyn_min a b = if dyn_cmp a b <= 0 then a else b
let dyn_max a b = if dyn_cmp a b >= 0 then a else b

let rec dyn_eq (a : dyn) (b : dyn) : bool =
  match a, b with
  | DInt x, DInt y -> x = y
  | DFloat x, DFloat y -> x = y
  | DBool x, DBool y -> x = y
  | DChar x, DChar y -> x = y
  | DStr x, DStr y -> x = y
  | DKw x, DKw y -> Clj_core.Keyword.equal x y
  | DSym x, DSym y -> Clj_core.Symbol.equal x y
  | DUnit, DUnit -> true
  | DOpt x, DOpt y ->
    (match x, y with Some u, Some v -> dyn_eq u v | None, None -> true | _ -> false)
  | DList x, DList y -> List.equal dyn_eq x y
  | DVec x, DVec y -> Clj_core.Vec.equal ~eq:dyn_eq x y
  | DSet x, DSet y -> Clj_core.Set.equal x y
  | DMap x, DMap y -> Clj_core.Map.equal ~eq:dyn_eq x y
  | _ -> false

(* seq-to-map coercion for map destructuring (Clojure
   seq-to-map-for-destructuring): an empty seq is {}, a single-element
   seq whose element is a map is that map, otherwise elements are
   alternating key/value pairs *)
let seq_to_map xs =
  match xs with
  | [] -> Clj_core.Map.of_list []
  | [ x ] ->
    (match x with
     | DMap m -> m
     | _ -> invalid_arg "seq->map: single element must be a map")
  | _ ->
    let rec pairs acc = function
      | k :: v :: rest -> pairs ((k, v) :: acc) rest
      | [] -> List.rev acc
      | _ -> invalid_arg "seq->map: odd element count"
    in
    Clj_core.Map.of_list (pairs [] xs)

let as_map = function
  | DMap m -> m
  | DList l -> seq_to_map l
  | DVec v -> seq_to_map (Clj_core.Vec.to_list v)
  | _ -> invalid_arg "dyn: expected map"

(* `namespace` on dyn: keywords and symbols may carry an ns prefix;
   Keyword.to_string keeps the leading ':' — strip it *)
let dyn_namespace = function
  | DKw k ->
    let s = Clj_core.Keyword.to_string k in
    let s = if String.length s > 0 && s.[0] = ':' then String.sub s 1 (String.length s - 1) else s in
    (match String.rindex_opt s '/' with Some i -> Some (String.sub s 0 i) | None -> None)
  | DSym s ->
    let s = Clj_core.Symbol.to_string s in
    (match String.rindex_opt s '/' with Some i -> Some (String.sub s 0 i) | None -> None)
  | _ -> None
let as_set = function DSet s -> s | _ -> invalid_arg "dyn: expected set"

(* merge dyn maps then re-assoc the values into a fresh (dyn, dyn) map —
   the canonical emitter representation of lg map<any,any> *)
let flat_merge base ms =
  let m = List.fold_left (fun acc x -> Clj_core.Map.merge acc x) base ms in
  List.fold_left
    (fun acc (k, v) -> Clj_core.Map.assoc acc k v)
    (Clj_core.Map.of_list []) (Clj_core.Map.to_list m)


let no_match () = failwith "match: no clause matched"

(* ---------- string / io helpers ----------
   Pure-OCaml implementations (String/Sys/channels only) so the runtime
   stays portable across native, bytecode, js_of_ocaml and melange.
   Unix/Str-dependent builtins (sh, regex helpers) are emitted inline
   by the compiler and guarded to native. *)

let find_sub_from s sub i =
  let n = String.length sub and sl = String.length s in
  let rec scan i =
    if i + n > sl then None
    else if String.sub s i n = sub then Some i
    else scan (i + 1)
  in
  scan i

(* literal (non-regex) split *)
let split_on sep s =
  if String.length sep = 0 then [ s ]
  else
    let rec go i acc =
      match find_sub_from s sep i with
      | Some p -> go (p + String.length sep) (String.sub s i (p - i) :: acc)
      | None -> List.rev (String.sub s i (String.length s - i) :: acc)
    in
    go 0 []

let str_contains s sub = match find_sub_from s sub 0 with Some _ -> true | None -> false

(* literal replace-all *)
let str_replace_lit m rep s =
  if String.length m = 0 then s
  else
    let b = Buffer.create (String.length s + 16) in
    let rec go i =
      match find_sub_from s m i with
      | Some p ->
        Buffer.add_substring b s i (p - i);
        Buffer.add_string b rep;
        go (p + String.length m)
      | None ->
        Buffer.add_substring b s i (String.length s - i);
        Buffer.contents b
    in
    go 0

let str_blank s = String.trim s = ""

let is_ws c = c = ' ' || c = '\t' || c = '\n' || c = '\r' || c = '\012'

let triml s =
  let n = String.length s in
  let rec first i = if i < n && is_ws s.[i] then first (i + 1) else i in
  let i = first 0 in
  if i = 0 then s else String.sub s i (n - i)

let trimr s =
  let rec last i = if i >= 0 && is_ws s.[i] then last (i - 1) else i in
  let i = last (String.length s - 1) in
  if i < 0 then "" else String.sub s 0 (i + 1)

(* bridges between the flat (dyn, dyn) payload of DMap and clj-core's
   (dyn, (dyn, dyn) nest) Map.t used by Map.get_in / assoc_in / update_in /
   select_keys on dyn maps *)
let rec nest_of_flat m =
  List.fold_left
    (fun acc (k, v) ->
      let n = match v with DMap s -> Clj_core.Map.Nest (nest_of_flat s) | d -> Clj_core.Map.Leaf d in
      Clj_core.Map.assoc acc k n)
    (Clj_core.Map.of_list []) (Clj_core.Map.to_list m)

let rec flat_of_nest m =
  List.fold_left
    (fun acc (k, n) ->
      Clj_core.Map.assoc acc k
        (match n with Clj_core.Map.Leaf d -> d | Clj_core.Map.Nest s -> DMap (flat_of_nest s)))
    (Clj_core.Map.of_list []) (Clj_core.Map.to_list m)

(* keyword-keyed variants: a (Keyword.t, dyn) lg map (TMap (kw, any)) <-> the
   dyn-keyed nest map the *_in APIs walk *)
let nest_map_of_dyn_map m =
  List.fold_left
    (fun acc (k, v) ->
      let n = match v with DMap s -> Clj_core.Map.Nest (nest_of_flat s) | d -> Clj_core.Map.Leaf d in
      Clj_core.Map.assoc acc (DKw k) n)
    (Clj_core.Map.of_list []) (Clj_core.Map.to_list m)

let dyn_map_of_nest_map m =
  List.fold_left
    (fun acc (k, n) ->
      match k with
      | DKw kw ->
        let d = match n with Clj_core.Map.Leaf d -> d | Clj_core.Map.Nest s -> DMap (flat_of_nest s) in
        Clj_core.Map.assoc acc kw d
      | _ -> acc)
    (Clj_core.Map.of_list []) (Clj_core.Map.to_list m)

let interpose sep xs =
  match xs with [] -> [] | x :: rest -> x :: List.concat_map (fun y -> [ sep; y ]) rest

let butlast xs = match List.rev xs with [] -> [] | _ :: t -> List.rev t
let last_opt xs = match xs with [] -> None | _ -> Some (List.nth xs (List.length xs - 1))
let second_opt xs = match xs with _ :: x :: _ -> Some x | _ -> None

let rec take_while f xs =
  match xs with [] -> [] | x :: t -> if f x then x :: take_while f t else []

let rec drop_while f xs =
  match xs with [] -> [] | x :: t -> if f x then drop_while f t else xs

let distinct xs =
  let rec go seen = function
    | [] -> List.rev seen
    | x :: t -> if List.mem x seen then go seen t else go (x :: seen) t
  in
  go [] xs

let frequencies xs =
  List.fold_left
    (fun m x -> Clj_core.Map.assoc m x (match Clj_core.Map.get m x with Some n -> n + 1 | None -> 1))
    (Clj_core.Map.of_list []) xs

let group_by f xs =
  List.fold_left
    (fun m x ->
      let k = f x in
      Clj_core.Map.assoc m k (match Clj_core.Map.get m k with Some vs -> vs @ [ x ] | None -> [ x ]))
    (Clj_core.Map.of_list []) xs

let dyn_truthy = function DBool b -> b | DUnit -> false | DOpt None -> false | _ -> true

(* ---- transient-style builders (FBIP lowering of owned update chains) ----
   The emitter lowers unique-owner conj/assoc/into/... spines to a mutable
   buffer + a single freeze, instead of n intermediate persistent values. *)

type 'a vbuilder = { mutable vbuf : 'a array; mutable vlen : int }

let vb_new () = { vbuf = [||]; vlen = 0 }
let vb_of_arr a = { vbuf = a; vlen = Array.length a }
let vb_of_vec v = vb_of_arr (Clj_core.Vec.to_array v)

let vb_push b x =
  if b.vlen >= Array.length b.vbuf then begin
    let nb = Array.make (max 8 (2 * (b.vlen + 1))) x in
    Array.blit b.vbuf 0 nb 0 b.vlen;
    b.vbuf <- nb
  end;
  b.vbuf.(b.vlen) <- x;
  b.vlen <- b.vlen + 1

let vb_set b i x = if i >= 0 && i < b.vlen then b.vbuf.(i) <- x
let vb_update b i f = if i >= 0 && i < b.vlen then b.vbuf.(i) <- f b.vbuf.(i)
let vb_pop b = if b.vlen > 0 then b.vlen <- b.vlen - 1
let vb_extend_vec b v =
  for i = 0 to Clj_core.Vec.count v - 1 do
    vb_push b (Clj_core.Vec.nth v i)
  done
let vb_extend_list b l = Clj_core.List.iter (vb_push b) l
let vb_extend_set b s = Clj_core.List.iter (vb_push b) (Clj_core.Set.to_list s)
let vb_freeze b = Clj_core.Vec.of_array (Array.sub b.vbuf 0 b.vlen)

type ('k, 'v) mbuilder = ('k, 'v) Hashtbl.t

let mb_new () = Hashtbl.create 16
let mb_of_list ps = let h = mb_new () in List.iter (fun (k, v) -> Hashtbl.replace h k v) ps; h
let mb_of_map m = let h = mb_new () in Clj_core.List.iter (fun (k, v) -> Hashtbl.replace h k v) (Clj_core.Map.to_list m); h
let mb_assoc b k v = Hashtbl.replace b k v
let mb_dissoc b k = Hashtbl.remove b k
let mb_update b k f = match Hashtbl.find_opt b k with Some v -> Hashtbl.replace b k (f v) | None -> failwith "update: missing key"
let mb_extend_map b m = Clj_core.List.iter (fun (k, v) -> mb_assoc b k v) (Clj_core.Map.to_list m)
let mb_assoc_pair b (k, v) = Hashtbl.replace b k v
let mb_freeze b = Clj_core.Map.of_list (Hashtbl.fold (fun k v acc -> (k, v) :: acc) b [])

type 'a sbuilder = ('a, unit) Hashtbl.t

let sb_new () = Hashtbl.create 16
let sb_of_list xs = let h = sb_new () in List.iter (fun x -> Hashtbl.replace h x ()) xs; h
let sb_of_set s = let h = sb_new () in Clj_core.List.iter (fun x -> Hashtbl.replace h x ()) (Clj_core.Set.to_list s); h
let sb_add b x = Hashtbl.replace b x ()
let sb_disj b x = Hashtbl.remove b x
let sb_extend_vec b v =
  for i = 0 to Clj_core.Vec.count v - 1 do
    sb_add b (Clj_core.Vec.nth v i)
  done
let sb_extend_list b l = Clj_core.List.iter (sb_add b) l
let sb_extend_set b s = Clj_core.List.iter (sb_add b) (Clj_core.Set.to_list s)
let sb_freeze b = Clj_core.Set.of_list (Hashtbl.fold (fun k _ acc -> k :: acc) b [])
