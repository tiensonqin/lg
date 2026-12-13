(* emit_lean.ml — Lean 4 backend for lg's verification-oriented subset.

   Scope: closed monomorphic defvariants (recursive included), pure
   recursive functions, algebraic expressions, if/let/match, options, and
   lists (lg vecs lower to Lean lists). Deliberately unsupported: maps,
   sets, atoms, keywords, symbols, IO, exceptions, dyn/any, ffi, ocaml.*
   interop — none of those have a place in proof-grade code.

   The emitter reuses infer.ml's typed AST and emit.ml's SCC grouping so
   mutually recursive def clusters become Lean `mutual .. end` blocks in
   topological order. *)

open Ast
open Typ

exception Unsupported of string

let unsupported what = raise (Unsupported what)

let buf_add = Buffer.add_string

(* lg identifier munging, same character rules as the OCaml backend but
   without OCaml's leading-lowercase constraint (Lean accepts either) *)
let lmunge name =
  let b = Buffer.create (String.length name) in
  String.iter
    (fun c ->
      match c with
      | '-' -> Buffer.add_string b "_"
      | '?' -> Buffer.add_string b "_p"
      | '!' -> Buffer.add_string b "_bang"
      | '*' -> Buffer.add_string b "_x"
      | '+' -> Buffer.add_string b "_plus"
      | '<' -> Buffer.add_string b "_lt"
      | '>' -> Buffer.add_string b "_gt"
      | '=' -> Buffer.add_string b "_eq"
      | '/' -> Buffer.add_string b "_ns_"
      | '.' -> Buffer.add_string b "_dot_"
      | c -> Buffer.add_char b c)
    name;
  Buffer.contents b

let binder_name bd = lmunge bd.bname ^ "__" ^ string_of_int bd.bid

let lean_keywords =
  [ "def"; "theorem"; "inductive"; "where"; "match"; "with"; "if"; "then";
    "else"; "let"; "in"; "fun"; "do"; "end"; "mutual"; "namespace"; "open";
    "import"; "structure"; "class"; "instance"; "type"; "Prop"; "Type"; "sorry";
    "axiom"; "example"; "have"; "show"; "by"; "rfl"; "infix"; "infixl";
    "infixr"; "notation"; "macro"; "syntax"; "elab"; "variable"; "universe";
    "prelude"; "set_option" ]

let safe n = if List.mem n lean_keywords then n ^ "_" else n

(* munged ctor name -> owning inductive type name, populated in a first
   pass over the modules before emission *)
let ctor_owner : (string, string) Hashtbl.t = Hashtbl.create 32

(* canonical list encodings: a variant with exactly one nullary ctor and
   one binary ctor whose tail field is the type itself maps to Lean's
   builtin List — preserving structural recursion and the List lemma
   library. type name -> (elem ty, nil ctor, cons ctor) *)
let listlike : (string, ty * string * string) Hashtbl.t = Hashtbl.create 8

let rec ty_mentions n t =
  match t with
  | Typ.TCon (tn, ts) -> tn = n || List.exists (ty_mentions n) ts
  | Typ.TList t1 | Typ.TVec t1 | Typ.TSeq t1 | Typ.TSet t1 | Typ.TAtom t1 | Typ.TOption t1 ->
    ty_mentions n t1
  | Typ.TTuple ts -> List.exists (ty_mentions n) ts
  | Typ.TFun (ts, r) -> List.exists (ty_mentions n) ts || ty_mentions n r
  | _ -> false

let detect_listlike n cs =
  let unary_nullary, binary =
    List.fold_left
      (fun (ns, bs) (c, flds) ->
        match flds with
        | [] -> (c :: ns, bs)
        | [ _; _ ] -> (ns, (c, flds) :: bs)
        | _ -> (ns, bs))
      ([], []) cs
  in
  match unary_nullary, binary with
  | [ nilc ], [ (consc, [ (_, hdty); (_, tlty) ]) ] ->
    (match repr tlty with
     | TCon (tn, []) when tn = n ->
       (* the head field must be the ELEMENT type, not the type itself —
           a binary tree (one nullary ctor, one binary ctor whose fields are
           both the type) is not a list; treating it as one makes lean_ty
           expand TCon -> List TCon -> List List TCon ... forever *)
       if ty_mentions n hdty then ()
       else Hashtbl.replace listlike n (hdty, lmunge nilc, lmunge consc)
     | _ -> ())
  | _ -> ()

let is_listlike n = Hashtbl.mem listlike n

(* munged ctor -> (elem ty, is_cons) when the ctor is a listlike nil/cons *)
let listlike_ctor c =
  Hashtbl.fold
    (fun _tn (elem, nilc, consc) acc ->
      match acc with
      | Some _ -> acc
      | None ->
        if c = nilc then Some (elem, false)
        else if c = consc then Some (elem, true)
        else None)
    listlike None

let is_listlike_cons c = match listlike_ctor c with Some (_, true) -> true | _ -> false
let is_listlike_nil c = match listlike_ctor c with Some (_, false) -> true | _ -> false

(* ---------- types ---------- *)

let rec lean_ty t =
  match repr t with
  | TInt -> "Int"
  | TFloat -> "Float"
  | TBool -> "Bool"
  | TChar -> "Char"
  | TString -> "String"
  | TUnit -> "Unit"
  | TList x | TVec x | TSeq x -> "(List " ^ lean_ty x ^ ")"
  | TOption x -> "(Option " ^ lean_ty x ^ ")"
  | TTuple ts -> "(" ^ String.concat " × " (List.map lean_ty ts) ^ ")"
  | TFun (args, r) ->
    "(" ^ String.concat " → " (List.map lean_ty args @ [ lean_ty r ]) ^ ")"
  | TCon (n, []) ->
    (match Hashtbl.find_opt listlike n with
     | Some (elem, _, _) -> "(List " ^ lean_ty elem ^ ")"
     | None -> String.capitalize_ascii (lmunge n))
  | TCon (n, args) ->
    "(" ^ String.capitalize_ascii (lmunge n) ^ " "
    ^ String.concat " " (List.map lean_ty args) ^ ")"
  | TVar v when v.rigid -> "α" ^ string_of_int v.id
  | TVar _ -> unsupported "unresolved type variable (monomorphize or annotate)"
  | TMap _ -> unsupported "map type — use attribute-per-relation style or lists"
  | TSet _ -> unsupported "set type"
  | TAtom _ -> unsupported "atom type — verification subset is pure"
  | TKeyword -> unsupported "keyword type"
  | TSymbol -> unsupported "symbol type"
  | TImplicit _ -> unsupported "implicit params"
  | TAny -> unsupported "dyn/any — verification subset is statically typed"

(* atomic types need no parens in application position *)
let lean_ty_atom t =
  let s = lean_ty t in
  if String.length s > 0 && s.[0] = '(' then s else s

(* ---------- expressions ---------- *)

let lean_str s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | '\t' -> Buffer.add_string b "\\t"
      | '\r' -> Buffer.add_string b "\\r"
      | c -> Buffer.add_char b c)
    s;
  Buffer.add_char b '"';
  Buffer.contents b

(* a call whose head resolves to one of these builtins is special-cased;
   anything else in the verification subset is a plain application *)
let arith = [ "+"; "-"; "*"; "/" ]
let cmp = [ "<"; ">"; "<="; ">=" ]

let cur_mod = ref ""



let lookup_ctor n =
  match Hashtbl.find_opt ctor_owner n with
  | Some t -> Some (t ^ "." ^ n)
  | None -> None

(* fself binder id -> Lean def name, set while emitting a top-level def body:
   self-calls inside a defn lower to ELocal of the fn's self binder *)
let self_binders : (int, string) Hashtbl.t = Hashtbl.create 8

let rec emit_expr (b : Buffer.t) (e : expr) : unit =
  match e.desc with
  | EInt i -> buf_add b (if i < 0 then "(" ^ string_of_int i ^ ")" else string_of_int i)
  | EFloat x -> buf_add b (Printf.sprintf "%g" x)
  | EBool x -> buf_add b (string_of_bool x)
  | EChar c -> buf_add b (Printf.sprintf "'%c'" c)
  | EStr s -> buf_add b (lean_str s)
  | ENil -> buf_add b "()"
  | EKeyword _ -> unsupported "keyword literal"
  | ESymbol _ -> unsupported "symbol literal"
  | ELocal bd ->
    (match Hashtbl.find_opt self_binders bd.bid with
     | Some n -> buf_add b n
     | None -> buf_add b (safe (binder_name bd)))
  | EGlobal (m, n, lgn) ->
    (match listlike_ctor (lmunge lgn) with
     | Some (elem, false) -> buf_add b ("(([] : List " ^ lean_ty elem ^ "))")
     | Some (_, true) ->
       (* bare cons ctor as a value: rarely used; expand to a lambda *)
       buf_add b "(fun a b => a :: b)"
     | None ->
     (match lookup_ctor (if m = !cur_mod then lmunge lgn else m ^ "." ^ lmunge n) with
     | Some c -> buf_add b c
     | None ->
       (match lookup_ctor (lmunge lgn) with
        | Some c -> buf_add b c
        | None ->
          if m = !cur_mod then buf_add b (safe (lmunge lgn))
          else buf_add b (safe (m ^ "." ^ lmunge n)))))
  | EBuiltin name -> buf_add b (emit_builtin_value name)
  | EFun fn -> emit_fn b fn
  | ECall (c, args) -> emit_call b c args
  | EIf (c', t', f') ->
    (* lg lowers `and`/`or` to if-chains; recognize the exact shapes and
       re-emit them as boolean operators — the generated conditions stay
       readable and proofs can use Bool algebra instead of if-splitting *)
    (match t'.desc, f'.desc with
     | _, EBool false ->
       buf_add b "(";
       emit_expr b c';
       buf_add b " && ";
       emit_expr b t';
       buf_add b ")"
     | EBool true, _ ->
       buf_add b "(";
       emit_expr b c';
       buf_add b " || ";
       emit_expr b f';
       buf_add b ")"
     | _ ->
       buf_add b "(if ";
       emit_expr b c';
       buf_add b " then ";
       emit_expr b t';
       buf_add b " else ";
       emit_expr b f';
       buf_add b ")")
  | EDo xs -> emit_do b xs
  | ELet (bs, body) -> emit_let b bs body
  | ETuple xs ->
    buf_add b "(";
    List.iteri (fun i x -> (if i > 0 then buf_add b ", "); emit_expr b x) xs;
    buf_add b ")"
  | EVecLit xs -> emit_veclit b e xs
  | EListLit xs -> emit_veclit b e xs
  | EMapLit _ -> unsupported "map literal"
  | ESetLit _ -> unsupported "set literal"
  | EMatchOpt _ -> emit_matchopt_chain b e
  | EOpt (Some x) -> buf_add b "(some "; emit_expr b x; buf_add b ")"
  | EOpt None ->
    (match repr e.ety with
     | TOption x -> buf_add b ("(none : Option " ^ lean_ty x ^ ")")
     | _ -> buf_add b "none")
  | EVariant _ -> emit_variant_match b e
  | EUnbox _ | EUnboxOpt _ | EBox _ | EDynVec _ | EDynMap _ ->
    unsupported "dyn boundary — verification subset is statically typed"
  | ETry _ -> unsupported "try/catch"
  | EOCamlCall _ | EOcamlGet _ -> unsupported "OCaml interop"

and uncapitalize s =
  if String.length s > 0 && s.[0] >= 'A' && s.[0] <= 'Z' then (
    let bs = Bytes.of_string s in
    Bytes.set bs 0 (Char.lowercase_ascii s.[0]);
    Bytes.to_string bs)
  else s

and emit_builtin_value = function
  | "not" -> "not"
  | name -> unsupported ("builtin as a value: " ^ name)

and emit_fn b fn =
  (match fn.fself with
   | Some _ -> unsupported "recursive local fn — use a top-level defn"
   | None -> ());
  buf_add b "(fun ";
  List.iter (fun p -> buf_add b (safe (binder_name p) ^ " ")) fn.params;
  buf_add b "=> ";
  emit_expr b fn.body;
  buf_add b ")"

and emit_do b xs =
  match List.rev xs with
  | [] -> buf_add b "()"
  | last :: rest ->
    buf_add b "(let _unit := ()";
    ignore last;
    (* fold: let _ := x1 in let _ := x2 in .. last *)
    let rec go = function
      | [] -> ()
      | x :: tl ->
        buf_add b "; let _ := (";
        emit_expr b x;
        buf_add b ")";
        go tl
    in
    go (List.rev rest);
    buf_add b "; ";
    emit_expr b last;
    buf_add b ")"

and emit_let b bs body =
  buf_add b "(";
  List.iter
    (fun (bd, x) ->
      buf_add b "let ";
      buf_add b (safe (binder_name bd));
      buf_add b " := ";
      emit_expr b x;
      buf_add b "; ")
    bs;
  emit_expr b body;
  buf_add b ")"

and emit_veclit b e xs =
  (match xs with
   | [] ->
     (match repr e.ety with
      | TVec x | TList x | TSeq x ->
        buf_add b ("((List.nil) : List " ^ lean_ty x ^ ")")
      | _ -> buf_add b "[]")
   | _ ->
     buf_add b "[";
     List.iteri (fun i x -> (if i > 0 then buf_add b ", "); emit_expr b x) xs;
     buf_add b "]")

(* fold a variadic arithmetic operator into left-assoc binary chain *)
and chain op args emit_one =
  match args with
  | [] -> "()"
  | [ x ] -> emit_one x
  | x :: rest ->
    List.fold_left (fun acc a -> "(" ^ acc ^ " " ^ op ^ " " ^ emit_one a ^ ")") (emit_one x) rest

and emit_call b c args =
  let arg_str a =
    let bb = Buffer.create 64 in
    emit_expr bb a;
    (* atomicity: literals and names need no parens, everything else does *)
    let atomic =
      match a.desc with
      | EInt _ | EBool _ | EStr _ | EChar _ | ELocal _ | EGlobal _ | EFloat _ -> true
      | _ -> false
    in
    let s = Buffer.contents bb in
    if atomic then s
    else if String.length s > 0 && s.[0] = '(' then s
    else "(" ^ s ^ ")"
  in
  match c.desc with
  | EBuiltin name ->
    (match name, args with
     | op, _ when List.mem op arith ->
       if op = "-" && List.length args = 1 then buf_add b ("(-" ^ arg_str (List.hd args) ^ ")")
       else buf_add b (chain op args arg_str)
     | "mod", [ x; y ] -> buf_add b ("(" ^ arg_str x ^ " % " ^ arg_str y ^ ")")
     | op, [ x; y ] when List.mem op cmp ->
       buf_add b ("(decide (" ^ arg_str x ^ " " ^ op ^ " " ^ arg_str y ^ "))")
     | "=", [ x; y ] -> buf_add b ("(decide (" ^ arg_str x ^ " = " ^ arg_str y ^ "))")
     | "not=", [ x; y ] -> buf_add b ("(decide (" ^ arg_str x ^ " ≠ " ^ arg_str y ^ "))")
     | "and", _ -> buf_add b (chain "&&" args arg_str)
     | "or", _ -> buf_add b (chain "||" args arg_str)
     | "not", [ x ] -> buf_add b ("(!" ^ arg_str x ^ ")")
     | "empty?", [ x ] -> buf_add b ("(" ^ arg_str x ^ ").isEmpty")
     | "count", [ x ] -> buf_add b
         (match repr x.ety with
          | TString -> "((" ^ arg_str x ^ ").utf8ByteSize : Int)"
          | _ -> "((" ^ arg_str x ^ ").length : Int)")
     | "first", [ x ] -> buf_add b ("(" ^ arg_str x ^ ").head?")
     | "rest", [ x ] -> buf_add b ("(" ^ arg_str x ^ ").tail")
     | "cons", [ x; xs ] -> buf_add b ("(" ^ arg_str x ^ " :: " ^ arg_str xs ^ ")")
     | "conj", [ xs; x ] -> buf_add b ("(" ^ arg_str xs ^ " ++ [" ^ arg_str x ^ "])")
     | "str", _ ->
       let string_arg a =
         match repr a.ety with
         | TString -> arg_str a
         | TInt -> "(_root_.LgRuntime.intString " ^ arg_str a ^ ")"
         | TBool -> "(_root_.LgRuntime.boolString " ^ arg_str a ^ ")"
         | TFloat -> "(_root_.LgRuntime.floatString " ^ arg_str a ^ ")"
         | TChar -> "(_root_.LgRuntime.charString " ^ arg_str a ^ ")"
         | _ -> arg_str a
       in
       buf_add b (chain "++" args string_arg)
     | "subs", [ source; start ] ->
       buf_add b
         ("(_root_.LgRuntime.subsString " ^ arg_str source ^ " " ^ arg_str start
          ^ " ((" ^ arg_str source ^ ").utf8ByteSize : Int))")
     | "subs", [ source; start; stop ] ->
       buf_add b
         ("(_root_.LgRuntime.subsString " ^ arg_str source ^ " " ^ arg_str start ^ " " ^ arg_str stop ^ ")")
     | "inc", [ x ] -> buf_add b ("(" ^ arg_str x ^ " + 1)")
     | "dec", [ x ] -> buf_add b ("(" ^ arg_str x ^ " - 1)")
     | _ -> unsupported ("builtin call: " ^ name))
  | EGlobal (_, _, lgn) when is_listlike_cons (lmunge lgn) && List.length args = 2 ->
    buf_add b ("(" ^ arg_str (List.nth args 0) ^ " :: " ^ arg_str (List.nth args 1) ^ ")")
  | EGlobal (_, _, lgn) when is_listlike_nil (lmunge lgn) && args = [] ->
    (match listlike_ctor (lmunge lgn) with
     | Some (elem, false) -> buf_add b ("(([] : List " ^ lean_ty elem ^ "))")
     | _ -> ())
  | _ ->
    (* constructor or plain function application *)
    let hd = Buffer.create 32 in
    emit_expr hd c;
    buf_add b ("(" ^ Buffer.contents hd);
    List.iter (fun a -> buf_add b (" " ^ arg_str a)) args;
    buf_add b ")"

(* match-on-option chains: each EMatchOpt node carries one real clause in
   either its some- or none-position, with the other position continuing
   the chain (another EMatchOpt/EVariant on the same scrutinee, a bare
   wildcard body, or the no-match terminator) *)
and emit_matchopt_chain b e =
  match e.desc with
  | EMatchOpt (se, _, _, _) ->
    let scrut = Buffer.create 32 in
    emit_expr scrut se;
    let some_clause = ref None and none_clause = ref None and wild = ref None in
    let is_cont x =
      match x.desc with
      | EMatchOpt (se2, _, _, _) when se2 == se -> true
      | ECall ({ desc = EBuiltin "no-match"; _ }, _) -> true
      | _ -> false
    in
    let rec walk x =
      match x.desc with
      | EMatchOpt (se2, nb, s_e, n_e) when se2 == se ->
        if is_cont s_e then begin
          none_clause := Some n_e;
          walk s_e
        end else if is_cont n_e then begin
          some_clause := Some (nb, s_e);
          walk n_e
        end else begin
          some_clause := Some (nb, s_e);
          none_clause := Some n_e
        end
      | ECall ({ desc = EBuiltin "no-match"; _ }, _) -> ()
      | _ -> wild := Some x
    in
    walk e;
    buf_add b ("(match " ^ Buffer.contents scrut ^ " with");
    (match !some_clause with
     | Some (nb, body) ->
       buf_add b (" | some " ^ safe (binder_name nb) ^ " => ");
       emit_expr b body
     | None -> ());
    (match !none_clause with
     | Some body ->
       buf_add b " | none => ";
       emit_expr b body
     | None -> ());
    (match !wild with
     | Some x ->
       buf_add b " | _ => ";
       emit_expr b x
     | None -> ());
    buf_add b ")"
  | _ -> assert false

(* recognize a chain of EVariant tests over one scrutinee as a single
   multi-clause Lean match. The chain is physically shared: infer builds
   nested EVariant nodes that all close over the same scrutinee expr. *)
and emit_variant_match b e =
  match e.desc with
  | EVariant (se, _, _, _, _) ->
    let scrut = Buffer.create 32 in
    emit_expr scrut se;
    let clauses = ref [] in
    let rec walk x =
      match x.desc with
      | EVariant (se2, vc, bs, te', next) when se2 == se ->
        clauses := (vc, bs, te') :: !clauses;
        walk next
      | ECall ({ desc = EBuiltin "no-match"; _ }, _) -> ()
      | _ -> clauses := ("_", [], x) :: !clauses
    in
    walk e;
    buf_add b ("(match " ^ Buffer.contents scrut ^ " with");
    List.iter
      (fun (vc, bs, body) ->
        buf_add b " | ";
        if vc = "_" then buf_add b "_"
        else begin
          let cn =
            match String.index_opt vc '.' with
            | Some i -> String.sub vc (i + 1) (String.length vc - i - 1)
            | None -> vc
          in
          let cn' = uncapitalize cn in
          (match listlike_ctor cn' with
           | Some (_, false) -> buf_add b "[]"
           | Some (_, true) ->
             (match bs with
              | [ b1; b2 ] ->
                buf_add b (safe (binder_name b1) ^ " :: " ^ safe (binder_name b2))
              | _ -> buf_add b "_")
           | None ->
             (match Hashtbl.find_opt ctor_owner cn' with
              | Some t -> buf_add b (t ^ "." ^ cn')
              | None -> buf_add b cn');
             List.iter (fun bd -> buf_add b (" " ^ safe (binder_name bd))) bs)
        end;
        buf_add b " => ";
        emit_expr b body)
      (List.rev !clauses);
    buf_add b ")"
  | _ -> assert false


(* dependency-aware variant clustering: a variant only joins a mutual
   inductive group when its fields genuinely reference another variant in
   the group. Over-grouping is harmless semantically but destroys proof
   ergonomics — `induction` does not support mutually inductive types. *)
let variant_refs cs =
  let rec collect acc t =
    match repr t with
    | TCon (n, args) -> List.fold_left collect (n :: acc) args
    | TList x | TVec x | TSeq x | TSet x | TAtom x | TOption x | TImplicit x -> collect acc x
    | TMap (k, v) -> collect (collect acc k) v
    | TTuple ts -> List.fold_left collect acc ts
    | TFun (ts, r) -> collect (List.fold_left collect acc ts) r
    | _ -> acc
  in
  List.fold_left (fun acc (_, flds) -> List.fold_left (fun a2 (_, t) -> collect a2 t) acc flds) [] cs

(* emit order for a module's variants: each cluster is the transitive
   forward-reference closure of its first un-emitted member, emitted when
   that member is reached in source order *)
let variant_clusters (m : modl) : string list list =
  let variants =
    List.filter_map (function TVariant (_, n, _, cs, _) -> Some (n, cs) | _ -> None) m.tops
  in
  let order = List.map fst variants in
  let refs_of n = match List.assoc_opt n variants with
    | Some cs -> List.filter (fun r -> List.mem r order) (variant_refs cs)
    | None -> []
  in
  (* transitive closure over references *)
  let closure seed =
    let rec grow seen work =
      match work with
      | [] -> seen
      | x :: tl ->
        if List.mem x seen then grow seen tl
        else grow (x :: seen) (refs_of x @ tl)
    in
    grow [] [ seed ]
  in
  let emitted = ref [] in
  List.filter_map
    (fun n ->
      if List.mem n !emitted then None
      else begin
        let cl = closure n in
        (* preserve source order within the cluster *)
        let cl = List.filter (fun x -> List.mem x cl) order in
        emitted := cl @ !emitted;
        Some cl
      end)
    order

(* ---------- proof scaffolding generation ----------

   When a module contains a state machine written to the verification
   conventions, the emitter appends a complete proof scaffolding to the
   generated file:

     - <X>-step : (fn [D op] D)      state transition function, whose body
                                     must dispatch each op constructor to a
                                     plain application of a top-level defn
     - <X>-run  : (fn [D ops] D)     trace runner (optional)
     - <X>-valid? : (fn [D] bool)    invariant checker
     - <X>-fresh? : (fn [D op] bool) per-event freshness checker (optional;
                                     defaults to no side conditions)

   Generated output (no sorry anywhere — the file compiles standalone):

     state_valid / op_fresh          Prop versions of the checkers
     Op_validity                     structure of per-op proof obligations
     valid_step / valid_run          fully proved, parameterized by any
                                     Op_validity instance

   The user proves each field of Op_validity in their own file and
   instantiates: valid_run V is then the end-to-end invariant theorem. *)

type sysobj = {
  state_ty : string;
  op_ty : string;
  ctors : (string * (string * ty) list) list; (* munged lean ctor, fields *)
  step_name : string;
  run_name : string option;
  valid_checker : string option;
  fresh_checker : string option;
  dispatch : (string * string * int) list; (* lean ctor -> callee munged, arity incl state *)
}

let ends_with s suf =
  let n = String.length s and m = String.length suf in
  n >= m && String.sub s (n - m) m = suf

(* walk the EVariant chain of a match on the op argument *)
let rec collect_variant_arms x acc =
  match x.desc with
  | EVariant (_, vc, _, te', next) -> collect_variant_arms next ((vc, te') :: acc)
  | ECall ({ desc = EBuiltin "no-match"; _ }, _) -> acc
  | _ -> acc

let strip_mod_prefix v =
  match String.index_opt v '.' with
  | Some i -> String.sub v (i + 1) (String.length v - i - 1)
  | None -> v

let detect_system (m : modl) : sysobj option =
  let defs =
    List.filter_map (function TDef d -> Some d | _ -> None) m.tops
  in
  let variants =
    List.filter_map (function TVariant (_, n, _, cs, _) -> Some (n, cs) | _ -> None) m.tops
  in
  let step =
    List.find_opt (fun (d : topdef) -> ends_with d.tname "-step") defs
  in
  match step with
  | None -> None
  | Some sd ->
    (match sd.texpr.desc with
     | EFun fn when List.length fn.params = 2 ->
       let st_p = List.nth fn.params 0 and op_p = List.nth fn.params 1 in
       (match repr st_p.bty, repr op_p.bty, repr sd.texpr.ety with
        | TCon (stn, []), TCon (opn, []), TFun (_, r) ->
          (match repr r with
           | TCon (rn, []) when rn = stn ->
             (match List.assoc_opt opn variants with
              | None -> None
              | Some cs ->
                let ctors =
                  List.map (fun (c, flds) -> (uncapitalize (lmunge c), flds)) cs
                in
                (* analyze the dispatch arms *)
                let arms = collect_variant_arms fn.body [] in
                let dispatch =
                  List.filter_map
                    (fun (vc, body) ->
                      let cn = uncapitalize (lmunge (strip_mod_prefix vc)) in
                      match body.desc with
                      | ECall (c, args) ->
                        (match c.desc with
                         | EGlobal (_, _, lgn) ->
                           let all_local =
                             List.for_all (fun a -> match a.desc with ELocal _ -> true | _ -> false) args
                           in
                           if all_local then Some (cn, lmunge lgn, List.length args)
                           else None
                         | _ -> None)
                      | _ -> None)
                    arms
                in
                let find_def suf =
                  match List.find_opt (fun (d : topdef) -> ends_with d.tname suf) defs with
                  | Some d -> Some (lmunge d.tname)
                  | None -> None
                in
                Some {
                  state_ty = String.capitalize_ascii (lmunge stn);
                  op_ty = String.capitalize_ascii (lmunge opn);
                  ctors;
                  step_name = lmunge sd.tname;
                  run_name = find_def "-run";
                  valid_checker = find_def "-valid?";
                  fresh_checker = find_def "-fresh?";
                  dispatch;
                })
           | _ -> None)
        | _ -> None)
     | _ -> None)

let emit_proofs b (sys : sysobj) =
  match sys.valid_checker with
  | None -> ()  (* no invariant checker — nothing to prove *)
  | Some validc ->
    buf_add b "-- ---- generated proof scaffolding: state machine validity ----\n\n";
    buf_add b ("def state_valid (d : " ^ sys.state_ty ^ ") : Prop := " ^ validc ^ " d = true\n\n");
    (match sys.fresh_checker with
     | Some fc ->
       buf_add b ("def op_fresh (d : " ^ sys.state_ty ^ ") (o : " ^ sys.op_ty ^ ") : Prop := " ^ fc ^ " d o = true\n\n")
     | None ->
       buf_add b ("def op_fresh (_d : " ^ sys.state_ty ^ ") (_o : " ^ sys.op_ty ^ ") : Prop := True\n\n"));
    (* proof obligations structure *)
    buf_add b "structure Op_validity where\n";
    List.iter
      (fun (cn, flds) ->
        match List.find_opt (fun (cn2, _, _) -> cn2 = cn) sys.dispatch with
        | None ->
          (* no qualifying dispatch arm (missing, or passes non-local args):
             the obligation is stated at step level so nothing is admitted *)
          buf_add b ("  " ^ cn ^ " : forall (d : " ^ sys.state_ty ^ ")");
          List.iter
            (fun (fn, ft) -> buf_add b (" (" ^ lmunge fn ^ " : " ^ lean_ty ft ^ ")"))
            flds;
          buf_add b ",\n    state_valid d -> op_fresh d (";
          if flds = [] then buf_add b (sys.op_ty ^ "." ^ cn)
          else begin
            buf_add b ("(" ^ sys.op_ty ^ "." ^ cn);
            List.iter (fun (fn, _) -> buf_add b (" " ^ lmunge fn)) flds;
            buf_add b ")"
          end;
          buf_add b (") ->\n    state_valid (" ^ sys.step_name ^ " d (");
          if flds = [] then buf_add b (sys.op_ty ^ "." ^ cn)
          else begin
            buf_add b ("(" ^ sys.op_ty ^ "." ^ cn);
            List.iter (fun (fn, _) -> buf_add b (" " ^ lmunge fn)) flds;
            buf_add b ")"
          end;
          buf_add b "))\n"
        | Some (_, callee, _arity) ->
          buf_add b ("  " ^ cn ^ " : forall (d : " ^ sys.state_ty ^ ")");
          List.iter
            (fun (fn, ft) -> buf_add b (" (" ^ lmunge fn ^ " : " ^ lean_ty ft ^ ")"))
            flds;
          buf_add b ",\n    state_valid d -> op_fresh d (";
          if flds = [] then buf_add b (sys.op_ty ^ "." ^ cn)
          else begin
            buf_add b ("(" ^ sys.op_ty ^ "." ^ cn);
            List.iter (fun (fn, _) -> buf_add b (" " ^ lmunge fn)) flds;
            buf_add b ")"
          end;
          buf_add b (") ->\n    state_valid (" ^ callee ^ " d");
          List.iter (fun (fn, _) -> buf_add b (" " ^ lmunge fn)) flds;
          buf_add b ")\n")
      sys.ctors;
    buf_add b "\n";
    (* valid_step — complete proof *)
    buf_add b ("theorem valid_step (V : Op_validity) (d : " ^ sys.state_ty ^ ") (o : " ^ sys.op_ty ^ ")\n");
    buf_add b "    (hv : state_valid d) (hf : op_fresh d o) :\n";
    buf_add b ("    state_valid (" ^ sys.step_name ^ " d o) := by\n");
    buf_add b "  match o with\n";
    List.iter
      (fun (cn, flds) ->
        match List.find_opt (fun (cn2, _, _) -> cn2 = cn) sys.dispatch with
        | None ->
          buf_add b ("  | " ^ sys.op_ty ^ "." ^ cn);
          List.iter (fun (fn, _) -> buf_add b (" " ^ lmunge fn)) flds;
          buf_add b " =>\n";
          buf_add b ("    exact V." ^ cn ^ " d");
          List.iter (fun (fn, _) -> buf_add b (" " ^ lmunge fn)) flds;
          buf_add b " hv hf\n"
        | Some (_, callee, _) ->
          ignore callee;
          buf_add b ("  | " ^ sys.op_ty ^ "." ^ cn);
          List.iter (fun (fn, _) -> buf_add b (" " ^ lmunge fn)) flds;
          buf_add b " =>\n";
          buf_add b ("    exact V." ^ cn ^ " d");
          List.iter (fun (fn, _) -> buf_add b (" " ^ lmunge fn)) flds;
          buf_add b " hv hf\n")
      sys.ctors;
    buf_add b "\n";
    (* fresh_trace + valid_run — complete proofs *)
    (match sys.run_name with
     | None -> ()
     | Some runn ->
       buf_add b ("def fresh_trace : " ^ sys.state_ty ^ " -> List " ^ sys.op_ty ^ " -> Prop\n");
       buf_add b "  | _, [] => True\n";
       buf_add b ("  | d, o :: ops => op_fresh d o /\\ fresh_trace (" ^ sys.step_name ^ " d o) ops\n\n");
       buf_add b ("theorem valid_run (V : Op_validity) (d : " ^ sys.state_ty ^ ") (ops : List " ^ sys.op_ty ^ ") :\n");
       buf_add b ("    state_valid d -> fresh_trace d ops -> state_valid (" ^ runn ^ " d ops) := by\n");
       buf_add b "  induction ops generalizing d with\n";
       buf_add b "  | nil => intro hv _; exact hv\n";
       buf_add b "  | cons o ops ih =>\n";
       buf_add b "    intro hv hf\n";
       buf_add b "    unfold fresh_trace at hf\n";
       buf_add b ("    have hstep : state_valid (" ^ sys.step_name ^ " d o) := valid_step V d o hv hf.1\n");
       buf_add b ("    exact ih (" ^ sys.step_name ^ " d o) hstep hf.2\n\n"))


let emit_variant_body b (_l, n, ps, cs) =
  if ps <> [] then unsupported "polymorphic defvariant (yet)";
  buf_add b ("inductive " ^ String.capitalize_ascii (lmunge n) ^ " where\n");
  List.iter
    (fun (c, flds) ->
      buf_add b ("  | " ^ uncapitalize (lmunge c));
      List.iter (fun (fn, t) -> buf_add b (" (" ^ lmunge fn ^ " : " ^ lean_ty t ^ ")")) flds;
      buf_add b "\n")
    cs

let emit_variant b v = emit_variant_body b v


(* measure form translation: ^{:termination ..} exprs are raw forms over
   the function's parameters. params is an assoc of lg-name -> lean binder
   name so references resolve to the suffixed binders actually emitted.
   Supported: param/global references, integer literals, applications,
   arithmetic — the measure language, not arbitrary lg. *)
let rec emit_measure params f =
  match f with
  | Syntax.Atom (_, Syntax.Symbol n) ->
    (match List.assoc_opt n params with
     | Some ln -> ln
     | None -> safe (lmunge n))
  | Syntax.Atom (_, Syntax.Int i) -> string_of_int i
  | Syntax.List (_, Syntax.Atom (_, Syntax.Symbol op) :: args)
    when List.mem op [ "+"; "-"; "*" ] && List.length args = 2 ->
    "(" ^ emit_measure params (List.nth args 0) ^ " " ^ op ^ " " ^ emit_measure params (List.nth args 1) ^ ")"
  | Syntax.List (_, Syntax.Atom (_, Syntax.Symbol f2) :: args) ->
    "(" ^ safe (lmunge f2) ^ String.concat "" (List.map (fun a -> " " ^ emit_measure params a) args) ^ ")"
  | _ -> unsupported "measure expression shape"

(* a measure expr is Nat-valued when built from sizeOf applications and
   arithmetic — those need no .toNat coercion, unlike lg ints which map
   to Lean Int (not well-founded) *)
let rec measure_is_nat f =
  match f with
  | Syntax.List (_, Syntax.Atom (_, Syntax.Symbol "sizeOf") :: _) -> true
  | Syntax.List (_, Syntax.Atom (_, Syntax.Symbol op) :: args)
    when List.mem op [ "+"; "-"; "*" ] && List.length args = 2 ->
    measure_is_nat (List.nth args 0) && measure_is_nat (List.nth args 1)
  | _ -> false

let emit_termination b d params =
  (match d.tterm with
   | Some es ->
     let conv f =
       let m = emit_measure params f in
       if measure_is_nat f then "(" ^ m ^ ")" else "(" ^ m ^ ").toNat"
     in
     let ms = List.map conv es in
     (match ms with
      | [ one ] -> buf_add b ("\ntermination_by " ^ one)
      | _ -> buf_add b ("\ntermination_by (" ^ String.concat ", " ms ^ ")"))
   | None -> ());
  (match d.tdecr with
   | Some t -> buf_add b ("\ndecreasing_by " ^ t ^ "\n")
   | None -> ())

let emit_topdef b (d : topdef) =
  match d.texpr.desc with
  | EFun fn ->
    buf_add b ("def " ^ safe (lmunge d.tname) ^ " ");
    (match fn.fself with
     | Some sb -> Hashtbl.replace self_binders sb.bid (safe (lmunge d.tname))
     | None -> ());
    List.iter
      (fun p -> buf_add b ("(" ^ safe (binder_name p) ^ " : " ^ lean_ty (repr p.bty) ^ ") "))
      fn.params;
    let ret =
      match repr d.texpr.ety with
      | TFun (_, r) -> r
      | _ -> TUnit
    in
    buf_add b (": " ^ lean_ty ret ^ " :=\n  ");
    emit_expr b fn.body;
    let param_names = List.map (fun p -> (p.bname, safe (binder_name p))) fn.params in
    emit_termination b d param_names;
    buf_add b "\n"
  | _ ->
    buf_add b ("def " ^ safe (lmunge d.tname) ^ " : " ^ lean_ty (repr d.texpr.ety) ^ " :=\n  ");
    emit_expr b d.texpr;
    buf_add b "\n"

let emit_program (mods : modl list) : string =
  List.iter
    (fun (m : modl) ->
      List.iter
        (function
          | TVariant (_, n, _, cs, _) ->
            detect_listlike n cs;
            List.iter
              (fun (c, _) -> Hashtbl.replace ctor_owner (uncapitalize (lmunge c)) (String.capitalize_ascii (lmunge n)))
              cs
          | _ -> ())
        m.tops)
    mods;
  let b = Buffer.create 4096 in
  buf_add b "-- generated by lg --backend=lean; do not edit\n\n";
  buf_add b {|namespace LgRuntime

def intString (x : Int) : String :=
  (inferInstance : ToString Int).toString x

def boolString (x : Bool) : String :=
  (inferInstance : ToString Bool).toString x

def charString (x : Char) : String :=
  (inferInstance : ToString Char).toString x

def natString (x : Nat) : String :=
  (inferInstance : ToString Nat).toString x

def subsString (s : String) (start stop : Int) : String :=
  let bytes := s.toByteArray
  let len := Int.ofNat bytes.size
  if start < 0 ∨ stop < start ∨ stop > len then
    panic! "subs index out of bounds"
  else
    String.fromUTF8! (bytes.extract start.natAbs stop.natAbs)

def padStart (s : String) (width : Nat) : String :=
  if s.length < width then
    String.ofList (List.replicate (width - s.length) '0') ++ s
  else s

def trimFraction (s : String) : String :=
  if s.toList.contains '.' then
    String.ofList (go s.toList.reverse).reverse
  else s
where
  go : List Char → List Char
    | '0' :: rest => go rest
    | '.' :: rest => rest
    | chars => chars

def floatToIntTrunc (x : Float) : Int :=
  if x < 0 then
    - Int.ofNat ((-x).toUInt64.toNat)
  else
    Int.ofNat (x.toUInt64.toNat)

def roundQuotientHalfEven (numerator denominator : Nat) : Nat :=
  let quotient := numerator / denominator
  let twiceRemainder := 2 * (numerator % denominator)
  if twiceRemainder < denominator then quotient
  else if twiceRemainder > denominator then quotient + 1
  else if quotient % 2 = 0 then quotient
  else quotient + 1

def scaledQuotient (mantissa : Nat) (binaryExponent decimalScale : Int) : Nat :=
  let (numerator, denominator) :=
    if binaryExponent ≥ 0 then
      if decimalScale ≥ 0 then
        (mantissa * 2 ^ binaryExponent.natAbs * 10 ^ decimalScale.natAbs, 1)
      else
        (mantissa * 2 ^ binaryExponent.natAbs, 10 ^ (-decimalScale).natAbs)
    else
      if decimalScale ≥ 0 then
        (mantissa * 10 ^ decimalScale.natAbs, 2 ^ (-binaryExponent).natAbs)
      else
        (mantissa, 2 ^ (-binaryExponent).natAbs * 10 ^ (-decimalScale).natAbs)
  roundQuotientHalfEven numerator denominator

def floatParts (x : Float) : Nat × Int :=
  let bits := x.toBits.toNat
  let fraction := bits % 2 ^ 52
  let exponentBits := (bits / 2 ^ 52) % 2048
  if exponentBits = 0 then
    (fraction, -1074)
  else
    (2 ^ 52 + fraction, Int.ofNat exponentBits - 1075)

def adjustedDigits (mantissa : Nat) (binaryExponent : Int) (precision : Nat)
    (initialExponent : Int) : Nat × Int :=
  let rec go : Nat → Int → Nat × Int
    | 0, exponent =>
      let scale := Int.ofNat (precision - 1) - exponent
      (scaledQuotient mantissa binaryExponent scale, exponent)
    | fuel + 1, exponent =>
      let scale := Int.ofNat (precision - 1) - exponent
      let quotient := scaledQuotient mantissa binaryExponent scale
      if quotient < 10 ^ (precision - 1) then
        go fuel (exponent - 1)
      else if quotient ≥ 10 ^ precision then
        go fuel (exponent + 1)
      else
        (quotient, exponent)
  go 16 initialExponent

def exponentString (exponent : Int) : String :=
  let digits := natString exponent.natAbs
  let padded := if digits.length < 2 then "0" ++ digits else digits
  (if exponent < 0 then "-" else "+") ++ padded

def floatString (x : Float) : String :=
  if x.isNaN then "nan"
  else if x.isInf then (if x < 0 then "-inf" else "inf")
  else if x == 0.0 then
    if (Float.toString x).toList.head? = some '-' then "-0" else "0"
  else
    let sign := if x < 0 then "-" else ""
    let ax := x.abs
    let precision := 6
    let firstExponent := floatToIntTrunc ax.log10.floor
    let (mantissa, binaryExponent) := floatParts ax
    let (digitCount, exponent) := adjustedDigits mantissa binaryExponent precision firstExponent
    let digits := padStart (natString digitCount) precision
    let body :=
      if exponent ≥ -4 && exponent < Int.ofNat precision then
        trimFraction
          (if exponent ≥ 0 then
            let position := (exponent + 1).toNat
            if position ≥ precision then
              digits ++ String.ofList (List.replicate (position - precision) '0')
            else
              (digits.take position).copy ++ "." ++ (digits.drop position).copy
          else
            "0." ++ String.ofList (List.replicate ((-exponent) - 1).toNat '0') ++ digits)
      else
        let mantissa := trimFraction ((digits.take 1).copy ++ "." ++ (digits.drop 1).copy)
        mantissa ++ "e" ++ exponentString exponent
    sign ++ body

end LgRuntime

|};

  List.iter
    (fun (m : modl) ->
      cur_mod := m.ocaml_name;
      Emit.cur_mod := m.ocaml_name;
      let clusters = variant_clusters m in
      let emitted_vars = ref [] in
      buf_add b ("namespace " ^ m.ocaml_name ^ "\n\n");
      let rec go tops =
        match tops with
        | [] -> ()
        | TVariant (_l, n, _ps, _cs, _doc) :: rest ->
          if List.mem n !emitted_vars then go rest
          else begin
            (* dependency-aware clustering: emit exactly the variants in this
               one's transitive reference cluster; members need not be
               consecutive in source order *)
            let cluster =
              match List.find_opt (fun cl -> List.mem n cl) clusters with
              | Some cl -> cl
              | None -> [ n ]
            in
            let all = TVariant (_l, n, _ps, _cs, _doc) :: rest in
            let members, others =
              List.partition
                (function TVariant (_, n2, _, _, _) -> List.mem n2 cluster | _ -> false)
                all
            in
            let vs =
              List.filter_map (function TVariant (l2, n2, ps2, cs2, _) -> Some (l2, n2, ps2, cs2) | _ -> None) members
            in
            let vs = List.filter (fun (_, vn, _, _) -> not (is_listlike vn)) vs in
            (match vs with
             | [] -> ()
             | [ one ] -> emit_variant b one; buf_add b "\n"
             | _ ->
               buf_add b "mutual\n";
               List.iter (fun v -> emit_variant_body b v; buf_add b "\n") vs;
               buf_add b "end\n\n");
            emitted_vars := cluster @ !emitted_vars;
            go others
          end
        | TDef d :: rest ->
          (* gather the consecutive def run for SCC grouping *)
          let rec collect acc = function
            | TDef x :: tl -> collect (x :: acc) tl
            | tl -> (List.rev acc, tl)
          in
          let run, rest' = collect [ d ] rest in
          let groups = Emit.fn_groups run in
          List.iter
            (fun (isrec, scc) ->
              match scc with
              | [ one ] when not isrec ->
                emit_topdef b one; buf_add b "\n"
              | _ ->
                buf_add b "mutual\n";
                List.iter (fun x -> emit_topdef b x; buf_add b "\n") scc;
                buf_add b "end\n\n")
            groups;
          go rest'
        | TEffect _ :: rest -> go rest  (* top-level effects have no place in the model *)
        | TExtern _ :: _ -> unsupported "extern-type"
        | TFfi _ :: _ -> unsupported "ffi"
      in
      go m.tops;
      (match detect_system m with
       | Some sys -> emit_proofs b sys
       | None -> ());
      buf_add b ("end " ^ m.ocaml_name ^ "\n\n"))
    mods;
  Buffer.contents b
