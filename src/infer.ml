(* Analyzer + Hindley-Milner inference: forms -> typed AST.

   Resolution order for a bare symbol: locals, then current-module defs, then
   builtins. A qualified symbol ns/name resolves through :require aliases or
   as a fully-qualified namespace reference. *)

open Syntax
open Typ
open Ast

(* ---------- environment ---------- *)

type vkind =
  | KLocal of Ast.binder
  | KGlobal of string * string  (* emitted ocaml module path, emitted name *)
  | KBuiltin

type vbind = { vscheme : scheme; vkind : vkind; vvariadic : bool }

type env = (string * vbind) list

(* ns -> (name -> gbind); gexp=false marks a def hidden by an .lgi *)
type gbind = { mutable gsch : scheme; gvar : bool; mutable gexp : bool }
type globals = (string, (string, gbind) Hashtbl.t) Hashtbl.t

type ctx = {
  modl : modl;
  globals : globals;
  mutable env : env;
  mutable self_results : ty list;
  mutable implicits : (ty * (unit -> expr)) list;  (* implicit dicts, innermost first *)
  mimplicits : (string * ty) list ref;           (* exported implicit defs of this module *)
  externs : (string, unit) Hashtbl.t;            (* (extern-type n) declared in this module *)
  declared : (string, ty * loc) Hashtbl.t;             (* (declare n) forward decls for mutual recursion *)
  variants : (string, vctor) Hashtbl.t;          (* defvariant ctor name -> info *)
  vtypes : (string, string list) Hashtbl.t;      (* defvariant type name -> ctor names *)
  multi_arity : (string, unit) Hashtbl.t;        (* multi-arity defn names — value use is a static error *)
  oaliases : (string * string) list ref;         (* ocaml.* requires: alias -> OCaml module path *)
  orefes : (string * string) list ref;           (* ocaml.* :refer entries: name -> OCaml module path *)

}
and vctor = { vc_ocaml : string; vc_scheme : scheme; vc_nfields : int }

(* ns -> (name * dict type) entries exported via (:implicits true) *)
let module_implicits : (string, (string * ty) list) Hashtbl.t = Hashtbl.create 16

(* ocaml.* interop: "<unit>.<oname>" -> cmi signature entry — populated by
   resolve_ocaml_value, consulted by infer_app_no_macro *)
let ocaml_fns : (string, ty list * Ocaml_sig.ocaml_lbl list * ty * bool) Hashtbl.t = Hashtbl.create 16

(* "<unit>.<oname>" -> (record_ty, field_ty) for OCaml record labels
   (`x/lbl r` emits `r.lbl`, not `Mod.lbl r`) *)
let ocaml_gets : (string, ty * ty) Hashtbl.t = Hashtbl.create 8

(* "<unit>/<oname>" -> field count for OCaml variant ctors — parallel to
   Emit.cur_v so ctor calls emit Unit.Ctor (a, b) *)
let ocaml_ctors : (string, int) Hashtbl.t = Hashtbl.create 16

(* --strict: heterogeneous literals must carry an explicit ^any-family
   annotation. [strict_ok] is set while descending into a meta form whose
   declared type is dyn-flavoured (any / vec any / map any _ / set any). *)
let strict = ref false
let strict_ok = ref false

let strict_decl t =
  match repr t with
  | TAny | TVec TAny | TSet TAny | TList TAny -> true
  | TMap (TAny, _) | TMap (_, TAny) -> true
  | _ -> false

let lookup env n = List.assoc_opt n env

(* Schemes visible while inferring [ctx]: lexical bindings plus global
   bindings.  Quantified variables do not count as environment constraints
   (see Typ.scheme_free_tvars); unquantified variables of monomorphic
   bindings do, so a later closure cannot incorrectly generalize a value
   shared with them. *)
let visible_schemes ctx =
  let local = List.map (fun (_, vb) -> vb.vscheme) ctx.env in
  Hashtbl.fold
    (fun _ tbl acc -> Hashtbl.fold (fun _ g acc -> g.gsch :: acc) tbl acc)
    ctx.globals local

let generalize_in_ctx ctx t =
  match free_tvars t [] with
  | [] -> mono t
  | _ -> generalize (visible_schemes ctx) t

(* ---------- name mangling ---------- *)

(* OCaml reserved words — a munged name matching one of these gets a
   trailing `_` so emitted identifiers always parse *)
let ocaml_keywords =
  [ "and"; "as"; "assert"; "asr"; "begin"; "class"; "constraint"; "do";
    "done"; "downto"; "else"; "end"; "exception"; "external"; "false";
    "for"; "fun"; "function"; "functor"; "if"; "in"; "include"; "inherit";
    "initializer"; "land"; "lazy"; "let"; "lor"; "lsl"; "lsr"; "lxor";
    "match"; "method"; "mod"; "module"; "mutable"; "new"; "nonrec";
    "object"; "of"; "open"; "or"; "private"; "rec"; "sig"; "struct";
    "then"; "to"; "true"; "try"; "type"; "val"; "virtual"; "when";
    "while"; "with" ]

let munge name =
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
  (* OCaml value identifiers can't start with a capital (ctor/module
     namespace) — lowercase a leading capital *)
  let s = Buffer.contents b in
  let s =
    if String.length s > 0 && s.[0] >= 'A' && s.[0] <= 'Z' then (
      let bs = Bytes.of_string s in
      Bytes.set bs 0 (Char.lowercase_ascii s.[0]);
      Bytes.to_string bs)
    else s
  in
  (* OCaml reserved words can't appear as identifiers — a user-chosen
     name like `val`/`type`/`module` would emit unparseable OCaml *)
  if List.mem s ocaml_keywords then s ^ "_" else s

let ocaml_mod_of_ns ns =
  String.split_on_char '.' ns
  |> List.map (fun seg ->
         let seg = String.map (fun c -> if c = '-' then '_' else c) seg in
         if String.length seg = 0 then "M"
         else if seg.[0] >= 'a' && seg.[0] <= 'z' then String.capitalize_ascii seg
         else if seg.[0] >= 'A' && seg.[0] <= 'Z' then seg
         else "M" ^ seg)
  |> String.concat "_"

(* ---------- type-expression parsing (for ^T metadata) ---------- *)

let primitive_type_names =
  [ "int"; "float"; "bool"; "char"; "string"; "keyword"; "symbol"; "unit"; "nil"; "any" ]

(* defvariant type name -> ocaml module that declares it; used by emit to
   qualify cross-module type references *)
let all_type_mods : (string, string) Hashtbl.t = Hashtbl.create 8

let annotation_name ctx loc name =
  let host path field =
    match Ocaml_sig.manifest_decl (path ^ "." ^ field) with
    | Some (_, owner) -> Ocaml_sig.flat_path owner ^ "." ^ field
    | None -> type_error loc ("unknown OCaml type " ^ name)
  in
  match String.index_opt name '/' with
  | Some i ->
    let alias = String.sub name 0 i in
    let field = String.sub name (i + 1) (String.length name - i - 1) in
    (match List.assoc_opt alias !(ctx.oaliases) with
     | Some path -> host path field
     | None ->
       (match List.assoc_opt alias ctx.modl.requires, Hashtbl.find_opt all_type_mods field with
        | Some ns, Some owner when ocaml_mod_of_ns ns = owner -> field
        | _ -> type_error loc ("unknown qualified type " ^ name)))
  | None ->
    match String.rindex_opt name '.' with
    | Some i ->
      let path = String.sub name 0 i in
      (match List.find_opt (fun (a, p) -> a = path || p = path) !(ctx.oaliases) with
       | Some (_, resolved) -> host resolved (String.sub name (i + 1) (String.length name - i - 1))
       | None -> name)
    | None -> name

let ty_of_form ?ctx ?(tbl = Hashtbl.create 7) f : ty =
  let nominal n = match ctx with None -> n | Some c -> annotation_name c (atom_loc f) n in
  let rec go = function
    | Quote (l, Atom (_, Symbol s)) -> go (Atom (l, Symbol ("'" ^ s)))
    | Atom (_, Symbol s) ->
      (match s with
       | "int" -> TInt | "float" -> TFloat | "bool" -> TBool | "char" -> TChar
       | "string" -> TString | "keyword" -> TKeyword | "symbol" -> TSymbol
       | "unit" -> TUnit | "any" -> TAny | "nil" -> TUnit
       | v when String.length v = 1 || v.[0] = '\'' ->
         (* type variable; same name maps to the same var within one
            annotation. Flexible (not rigid): it unifies with what the
            body actually is, then generalize() makes it polymorphic —
            this is what lets `(fn [a (implicit (fn [a] string))] string)`
            dispatch on the call-site type. *)
         (match Hashtbl.find_opt tbl v with
          | Some t -> t
          | None -> let t = fresh_var () in Hashtbl.replace tbl v t; t)
       | v -> TCon (nominal v, []))
    | List (_, [ t ]) -> go t  (* parenthesized type: (any), (my-record) *)
    | List (_, [ Atom (_, Symbol "vec"); t ]) -> TVec (go t)
    | List (_, [ Atom (_, Symbol "list"); t ]) -> TList (go t)
    | List (_, [ Atom (_, Symbol "set"); t ]) -> TSet (go t)
    | List (_, [ Atom (_, Symbol "atom"); t ]) -> TAtom (go t)
    | List (_, [ Atom (_, Symbol "option"); t ]) -> TOption (go t)
    | List (_, [ Atom (_, Symbol "seq"); t ]) -> TSeq (go t)
    | List (_, [ Atom (_, Symbol "implicit"); t ]) -> TImplicit (go t)
    | List (_, [ Atom (_, Symbol "map"); k; v ]) -> TMap (go k, go v)
    | List (_, Atom (_, Symbol "tuple") :: ts) -> TTuple (List.map go ts)
    | List (_, Atom (_, Symbol "fn") :: Vector (_, args) :: rest) ->
      let ret =
        match rest with
        | [ r ] -> go r
        | [ Atom (_, Symbol "->"); r ] -> go r
        | _ -> raise (Type_error (atom_loc f, "malformed (fn [...] ret) type"))
      in
      TFun (List.map go (Array.to_list args), ret)
    | List (_, Atom (_, Symbol n) :: ts) -> TCon (nominal n, List.map go ts)
    | bad -> raise (Type_error (atom_loc bad, "unsupported type expression"))
  in
  go f

(* scan a form's metadata for `^:implicit` / `^{:implicit T}`:
   None = not implicit, Some None = implicit (key = inferred type),
   Some (Some t) = implicit (key = declared T) *)
let rec implicit_ann ctx f : ty option option =
  match f with
  | Meta (_, m, inner) ->
    (match implicit_ann ctx inner with
     | Some _ as r -> r
     | None ->
       (match m with
        | Atom (_, Keyword "implicit") | Atom (_, Symbol "implicit") -> Some None
        | Map (_, kvs) ->
          (match
             List.find_map
               (fun (k, v) ->
                 match k with
                 | Atom (_, Keyword "implicit") | Atom (_, Symbol "implicit") -> Some v
                 | _ -> None)
               kvs
           with
           | Some (Atom (_, Bool true)) | None -> Some None
           | Some tf -> Some (try Some (ty_of_form ~ctx tf) with Type_error _ | Err.E _ -> None))
        | _ -> None))
  | _ -> None

(* Split metadata attached to a form.
   Returns (mode_hint, type_annotation option, inner form). *)
let rec split_meta ctx = function
  | Meta (_, m, f) ->
    let mh, ta, inner = split_meta ctx f in
    let mh' =
      match m with
      | Atom (_, Keyword "local") -> Some Local
      | Atom (_, Keyword "owned") -> Some Owned
      | Atom (_, Keyword "shared") -> Some Shared
      | _ -> mh
    in
    let ta' =
      match ta with
      | Some _ -> ta
      | None ->
        (match m with
         | Atom (_, Keyword k) when List.mem k primitive_type_names ->
           (try Some (ty_of_form ~ctx (Atom (no_loc, Symbol k)))
            with Type_error (ml, msg) -> type_error ml msg | Err.E _ as e -> raise e)
         | Atom (_, Symbol _) -> (try Some (ty_of_form ~ctx m) with Type_error (ml, msg) -> type_error ml msg | Err.E _ as e -> raise e)
         | List _ -> (try Some (ty_of_form ~ctx m) with Type_error (ml, msg) -> type_error ml msg | Err.E _ as e -> raise e)
         | Map (_, kvs) ->
           List.iter
             (fun (k, _) ->
               match k with
               | Atom (_, Keyword k) when List.mem k [ "sig"; "implicit"; "local"; "owned"; "shared"; "termination"; "decreasing" ] -> ()
               | Atom (kl, Keyword k) -> type_error kl ("unknown meta key :" ^ k)
               | f -> type_error (atom_loc f) "meta keys must be keywords")
             kvs;
           (match
              List.find_map (fun (k, v) -> match k with Atom (_, Keyword "sig") -> Some v | _ -> None) kvs
            with
            | Some sigf -> (try Some (ty_of_form ~ctx sigf) with Type_error (ml, msg) -> type_error ml msg | Err.E _ as e -> raise e)
            | None -> None)
         | _ -> None)
    in
    (mh', ta', inner)
  | f -> (None, None, f)

(* ---------- builtins ---------- *)

let scheme_of_ty sty = { svars = free_tvars sty []; sty }
let fn_t args ret = TFun (args, ret)

(* Table of builtin names -> thunk producing a fresh type each call.
   Builtins whose inference needs argument types (numeric ops, map, get, ...)
   are also listed here so bare-symbol resolution succeeds; their real typing
   happens in the special handlers in infer_app. *)
let builtin_table : (string, unit -> ty) Hashtbl.t = Hashtbl.create 131

(* name -> builtin namespace: entries in lg.str/lg.io/lg.set resolve only
   qualified (`alias/name` via :require, or the full `lg.str/name`). The
   `lg.*` namespace family is reserved for builtin namespaces. *)
let builtin_ns : (string, string) Hashtbl.t = Hashtbl.create 31

let reg n t = Hashtbl.replace builtin_table n t

let reg_ns ns n t = reg n t; Hashtbl.replace builtin_ns n ns

let builtin_ns_member ns n =
  match Hashtbl.find_opt builtin_ns n with Some tns -> tns = ns | None -> false

let builtin_names () =
  Hashtbl.fold (fun n _ acc -> if Hashtbl.mem builtin_ns n then acc else n :: acc) builtin_table []

let builtin_ns_names ns =
  Hashtbl.fold (fun n tns acc -> if tns = ns then n :: acc else acc) builtin_ns []

let builtin_namespaces = [ "lg.str"; "lg.io"; "lg.set" ]

(* Derived functions use the ordinary lg reader and inferencer. Keep the
   parsed forms, never a typed body shared by different instantiations. *)
let core_functions =
  let entry = function
    | List (_, Atom (_, Symbol "defn") :: Atom (_, Symbol name) :: Vector (_, ps) :: body) ->
      name, (ps, body)
    | f -> type_error (atom_loc f) "expected a core function definition"
  in
  List.map entry (Reader.read_file ~file:"lib/core.lg" Embedded_runtime.core_src)

let () =
  List.iter (fun (name, _) -> reg name (fun () -> fresh_var ())) core_functions;
  let v () = fresh_var () in
  let f args ret = fn_t args ret in
  (* numeric family: '+' etc. typed per call by infer_numeric *)
  List.iter
    (fun n -> reg n (fun () -> let a = v () in f [ a; a ] a))
    [ "+"; "-"; "*"; "/"; "+."; "-."; "*."; "/."; "<"; "<="; ">"; ">=" ];
  reg "inc" (fun () -> f [ TInt ] TInt);
  reg "dec" (fun () -> f [ TInt ] TInt);
  reg "mod" (fun () -> f [ TInt; TInt ] TInt);
  reg "abs" (fun () -> f [ TInt ] TInt);
  reg "float" (fun () -> f [ v () ] TFloat);
  reg "int" (fun () -> f [ v () ] TInt);
  reg "=" (fun () -> let a = v () in f [ a; a ] TBool);
  reg "not=" (fun () -> let a = v () in f [ a; a ] TBool);
  reg "not" (fun () -> f [ TBool ] TBool);
  reg "identity" (fun () -> let a = v () in f [ a ] a);
  reg "constantly" (fun () -> let a = v () and b = v () in f [ a ] (f [ b ] a));
  (* lists *)
  reg "list" (fun () -> let a = v () in f [ a ] (TList a));
  reg "uncons" (fun () -> let a = v () in f [ TSeq a ] (TOption (TTuple [a; TSeq a])));
  reg "cons" (fun () -> let a = v () in f [ a; TSeq a ] (TSeq a));
  reg "tuple" (fun () -> f [ v () ] TUnit);  (* variadic; real typing in the special arm *)
  reg "concat" (fun () -> let a = v () in f [ TList a; TList a ] (TList a));
  reg "empty?" (fun () -> f [ v () ] TBool);
  reg "count" (fun () -> f [ v () ] TInt);
  (* collections resolved by arg type at special-handler level *)
  List.iter
    (fun n -> reg n (fun () -> let a = v () in f [ a ] a))
    [ "first"; "next"; "rest"; "seq"; "get"; "nth"; "conj"; "range"; "apply" ];
  reg "keys" (fun () -> let k = v () and x = v () in f [ TMap (k, x) ] (TList k));
  reg "vals" (fun () -> let k = v () and x = v () in f [ TMap (k, x) ] (TList x));
  reg "assoc" (fun () -> let c = v () and k = v () and x = v () in f [ c; k; x ] c);
  reg "dissoc" (fun () -> let k = v () and x = v () in f [ TMap (k, x); k ] (TMap (k, x)));
  reg "req!" (fun () -> let k = v () and x = v () in f [ TMap (k, x); k ] x);
  reg "find" (fun () -> let k = v () and x = v () in f [ TMap (k, x); k ] (TOption (TVec TAny)));
  reg "dissoc-in" (fun () -> let k = v () and x = v () in f [ TMap (k, x); v () ] (TMap (k, x)));
  reg "seq->map" (fun () -> f [ v () ] (TMap (TAny, TAny)));
  reg "merge-with" (fun () -> let k = v () and x = v () in f [ f [ x; x ] x; TMap (k, x); TMap (k, x) ] (TMap (k, x)));
  reg "update-keys" (fun () -> let k = v () and k2 = v () and x = v () in f [ f [ k ] k2; TMap (k, x) ] (TMap (k2, x)));
  reg "update-vals" (fun () -> let k = v () and x = v () and y = v () in f [ f [ x ] y; TMap (k, x) ] (TMap (k, y)));
  reg "rename-keys" (fun () -> let k = v () and x = v () in f [ TMap (k, x); TMap (k, k) ] (TMap (k, x)));
  reg "submap?" (fun () -> let k = v () and x = v () in f [ TMap (k, x); TMap (k, x) ] TBool);
  reg "some-vals" (fun () -> let k = v () and x = v () in f [ TMap (k, TOption x) ] (TMap (k, x)));
  reg "namespace" (fun () -> f [ v () ] (TOption TString));
  reg "qualified-keyword?" (fun () -> f [ v () ] TBool);
  reg "simple-keyword?" (fun () -> f [ v () ] TBool);
  reg "map-entry?" (fun () -> f [ v () ] TBool);
  reg "opt->map" (fun () -> let a = v () and k = v () and x = v () in f [ TOption a ] (TMap (k, x)));
  reg "opt->vec" (fun () -> let a = v () and e = v () in f [ TOption a ] (TVec e));
  reg "contains?" (fun () -> f [ v (); v () ] TBool);
  reg "merge" (fun () -> let k = v () and x = v () in f [ TMap (k, x); TMap (k, x) ] (TMap (k, x)));
  reg "vec" (fun () -> let a = v () in f [ TList a ] (TVec a));
  reg "peek" (fun () -> let a = v () in f [ TVec a ] (TOption a));
  reg "pop" (fun () -> let a = v () in f [ TVec a ] (TVec a));
  reg "set" (fun () -> let a = v () in f [ TList a ] (TSet a));
  reg "disj" (fun () -> let a = v () in f [ TSet a; a ] (TSet a));
  (* lg.set — clojure.set: qualified access only, e.g. set/union *)
  List.iter
    (fun n -> reg_ns "lg.set" n (fun () -> let a = v () in f [ TSet a; TSet a ] (TSet a)))
    [ "union"; "intersection"; "difference" ];
  List.iter
    (fun n -> reg_ns "lg.set" n (fun () -> let a = v () in f [ TSet a; TSet a ] TBool))
    [ "subset?"; "superset?" ];
  reg_ns "lg.set" "select" (fun () -> let a = v () in f [ f [ a ] TBool; TSet a ] (TSet a));
  reg "atom" (fun () -> let a = v () in f [ a ] (TAtom a));
  reg "deref" (fun () -> let a = v () in f [ TAtom a ] a);
  reg "reset!" (fun () -> let a = v () in f [ TAtom a; a ] a);
  reg "swap!" (fun () -> let a = v () in f [ TAtom a; f [ a ] a ] a);
  reg "str" (fun () -> f [ v () ] TString);
  reg "name" (fun () -> f [ v () ] TString);
  reg "keyword" (fun () -> f [ TString ] TKeyword);
  reg "symbol" (fun () -> f [ TString ] TSymbol);
  reg "println" (fun () -> f [ v () ] TUnit);
  reg "exit" (fun () -> f [ TInt ] (fresh_var ()));
  (* exceptions: exn is the opaque OCaml exception handle; `throw`
     re-raises it, `(exn s)` builds `Failwith s`, `exn-message` renders *)
  reg "exn" (fun () -> f [ TString ] (TCon ("exn", [])));
  reg "exn-message" (fun () -> f [ TCon ("exn", []) ] TString);
  reg "throw" (fun () -> let r = v () in f [ TCon ("exn", []) ] r);
  reg "print" (fun () -> f [ v () ] TUnit);
  reg "pr-str" (fun () -> f [ v () ] TString);
  reg "map" (fun () -> f [ v (); v () ] (v ()));
  reg "filter" (fun () -> f [ v (); v () ] (v ()));
  reg "reduce" (fun () -> f [ v (); v (); v () ] (v ()));
  reg "mapv" (fun () -> f [ v (); v () ] (TVec (v ())));
  reg "filterv" (fun () -> f [ v (); v () ] (TVec (v ())));
  reg "into" (fun () -> let a = v () in f [ TVec a; v () ] (TVec a));
  reg "take" (fun () -> let c = v () in f [ TInt; c ] c);
  reg "drop" (fun () -> let c = v () in f [ TInt; c ] c);
  reg "some?" (fun () -> let a = v () in f [ TOption a ] TBool);
  reg "none?" (fun () -> let a = v () in f [ TOption a ] TBool);
  reg "select-keys" (fun () -> let k = v () and x = v () in f [ TMap (k, x); v () ] (TMap (k, x)));
  reg "update" (fun () -> let k = v () and x = v () in f [ TMap (k, x); k; v () ] (TMap (k, x)));
  reg "get-in" (fun () -> f [ TMap (TKeyword, TAny); v () ] (TOption TAny));
  reg "assoc-in" (fun () -> f [ TMap (TKeyword, TAny); v (); TAny ] (TMap (TKeyword, TAny)));
  reg "update-in" (fun () -> f [ TMap (TKeyword, TAny); v (); v () ] (TMap (TKeyword, TAny)));
  reg "mapcat" (fun () -> let a = v () and b = v () in f [ f [ a ] (TList b); v () ] (TList b));
  reg "reverse" (fun () -> let a = v () in f [ a ] a);
  reg "distinct" (fun () -> let a = v () in f [ a ] a);
  reg "second" (fun () -> f [ v () ] (v ()));
  reg "last" (fun () -> f [ v () ] (v ()));
  reg "butlast" (fun () -> f [ v () ] (v ()));
  reg "min" (fun () -> let a = v () in f [ a; a ] a);
  reg "max" (fun () -> let a = v () in f [ a; a ] a);
  reg "every?" (fun () -> let a = v () in f [ f [ a ] TBool; v () ] TBool);
  reg "some" (fun () -> let a = v () in f [ f [ a ] TBool; v () ] TBool);
  reg "take-while" (fun () -> let a = v () in f [ f [ a ] TBool; TList a ] (TList a));
  reg "drop-while" (fun () -> let a = v () in f [ f [ a ] TBool; TList a ] (TList a));
  reg "zipmap" (fun () -> let k = v () and x = v () in f [ v (); v () ] (TMap (k, x)));
  reg "sort" (fun () -> f [ v () ] (v ()));
  reg "sort-by" (fun () -> let a = v () and k = v () in f [ f [ a ] k; v () ] (v ()));
  (* lg.io — io/system builtins. slurp/spit/argv/env/file-exists? work on
     every backend; sh/read-line/now-ms emit Unix code, native-only. *)
  List.iter (fun n -> reg_ns "lg.io" n (fun () -> f [ TString ] TString)) [ "slurp"; "sh" ];
  reg_ns "lg.io" "spit" (fun () -> f [ TString; TString ] TUnit);
  reg_ns "lg.io" "env" (fun () -> f [ TString ] (TOption TString));
  reg_ns "lg.io" "file-exists?" (fun () -> f [ TString ] TBool);
  List.iter (fun (name, signatures) ->
      reg_ns "lg.str" name (fun () -> Primitive.default_type (List.hd signatures)))
    Primitive.strings;
  (* Regular expressions use a backend-specific runtime. *)
  List.iter
    (fun n -> reg_ns "lg.str" n (fun () -> f [ TString; TString ] (TOption TString)))
    [ "re-find"; "re-matches" ];
  List.iter
    (fun n -> reg_ns "lg.str" n (fun () -> f [ TString; TString ] (TList TString)))
    [ "re-seq"; "re-split" ];
  reg_ns "lg.str" "re-replace" (fun () -> f [ TString; TString; TString ] TString);
  (* 0-arity: the reg scheme only names the builtin for resolution; the
     special arms below assign the real [] arity *)
  reg_ns "lg.io" "read-line" (fun () -> f [ TUnit ] (TOption TString));
  reg_ns "lg.io" "argv" (fun () -> f [ TUnit ] (TList TString));
  reg_ns "lg.io" "now-ms" (fun () -> f [ TUnit ] TInt);
  (* lazy seq producers/realizers — special arms below assign exact types *)
  reg "lazy-seq" (fun () -> let a = v () in f [ TSeq a ] (TSeq a));
  reg "doall" (fun () -> let a = v () in f [ TSeq a ] (TList a));
  reg "dorun" (fun () -> f [ v () ] TUnit);
  reg "iterate" (fun () -> let a = v () in f [ f [ a ] a; a ] (TSeq a));
  reg "repeat" (fun () -> let a = v () in f [ a ] (TSeq a));
  reg "repeatedly" (fun () -> let a = v () in f [ f [ TUnit ] a ] (TSeq a));
  reg "cycle" (fun () -> let a = v () in f [ v () ] (TSeq a));
  reg "interleave" (fun () -> let a = v () in f [ v (); v () ] (TSeq a));
  reg "map-indexed" (fun () -> let a = v () and b = v () in f [ f [ TInt; a ] b; v () ] (TSeq b));
  reg "keep" (fun () -> let a = v () and b = v () in f [ f [ a ] (TOption b); v () ] (TSeq b));
  reg "filter-map" (fun () -> let a = v () and b = v () in f [ f [ a ] (TOption b); v () ] (TSeq b));
  reg "take-nth" (fun () -> let a = v () in f [ TInt; v () ] (TSeq a));
  reg "partition" (fun () -> let a = v () in f [ TInt; v () ] (TSeq (TSeq a)));
  reg "partition-all" (fun () -> let a = v () in f [ TInt; v () ] (TSeq (TSeq a)));
  reg "nthrest" (fun () -> let a = v () in f [ v (); TInt ] (TSeq a));
  reg "drop-last" (fun () -> let a = v () in f [ TInt; v () ] (TSeq a));
  reg "take-last" (fun () -> let a = v () in f [ TInt; v () ] (TSeq a));
  reg "split-at" (fun () -> let a = v () in f [ TInt; v () ] (TVec (TSeq a)));
  reg "split-with" (fun () -> let a = v () in f [ f [ a ] TBool; v () ] (TVec (TSeq a)));
  reg "reductions" (fun () -> let a = v () and s = v () in f [ f [ s; a ] s; s; v () ] (TSeq s));
  reg "dedupe" (fun () -> let a = v () in f [ v () ] (TSeq a));
  reg "remove" (fun () -> let a = v () in f [ f [ a ] TBool; v () ] (TSeq a));
  reg "not-empty" (fun () -> let a = v () in f [ v () ] (TOption (TSeq a)));
  List.iter (fun (name, signatures) ->
      reg name (fun () -> Primitive.default_type (List.hd signatures)))
    Primitive.predicates

let is_numeric_op = function "+" | "-" | "*" | "/" | "+." | "-." | "*." | "/." -> true | _ -> false
let is_cmp_op = function "<" | "<=" | ">" | ">=" -> true | _ -> false

let is_special_builtin = function
  | "first" | "uncons" | "next" | "rest" | "seq" | "get" | "nth" | "conj" | "assoc"
  | "dissoc" | "map" | "filter" | "reduce" | "mapv" | "filterv" | "into"
  | "apply" | "kw-get" | "req!" | "contains?" | "empty?" | "count" | "range" | "int" | "float" | "name"
  | "take" | "drop" | "cons" | "tuple"
  | "concat" | "merge" | "list"
  | "str" | "println" | "print" | "pr-str" | "swap!"
  | "select-keys" | "update" | "get-in" | "assoc-in" | "update-in"
  | "partial" | "mapcat" | "reverse" | "distinct" | "second"
  | "last" | "butlast" | "min" | "max" | "every?" | "some" | "take-while"
  | "drop-while" | "zipmap" | "sort" | "sort-by"
  | "vec" | "set" | "read-line" | "argv" | "now-ms"
  | "lazy-seq" | "doall" | "dorun" | "iterate" | "repeat" | "repeatedly"
  | "cycle" | "interleave" | "map-indexed" | "keep" | "filter-map" | "take-nth"
  | "partition" | "partition-all" | "nthrest" | "drop-last" | "take-last"
  | "split-at" | "split-with" | "reductions" | "dedupe" | "remove" | "not-empty"
  | "keyword" | "symbol" -> true
  | _ -> false

(* ---------- inference ---------- *)

(* Builtins that emit a real first-class value (dispatch closure); keep in
   sync with `emit_builtin_value` in src/emit.ml. A special builtin used as
   a value but missing here is a static error — never a runtime failwith. *)
let value_builtin_ok name =
  Primitive.mem name || match name with
  | "*" | "*." | "+" | "+." | "-" | "-." | "/" | "/." | "<" | "<=" | "=" | ">" | ">="
  | "abs" | "atom" | "conj" | "cons"
  | "constantly" | "count" | "cycle" | "dec" | "dedupe" | "deref" | "distinct" | "doall"
  | "dorun" | "drop" | "drop-while" | "empty?" | "every?" | "exit"
  | "file-exists?" | "filter" | "filter-map" | "first" | "uncons" | "fold"
  | "identity" | "inc" | "interleave"
  | "iterate" | "keep" | "keys"
  | "map" | "map-indexed" | "mapcat" | "max" | "min" | "mod"
  | "next" | "none?" | "not" | "not=" | "nth" | "nthrest"
  | "pr-str" | "print" | "println" | "reduce" | "reductions" | "remove"
  | "repeat" | "reset!" | "rest" | "reverse" | "second" | "seq"
  | "slurp" | "some" | "some?" | "sort" | "sort-by" | "split-at"
  | "union" | "intersection" | "difference" | "subset?" | "superset?" | "select"
  | "split-with" | "str" | "swap!" | "take" | "take-nth"
  | "take-while" | "vals" | "vec"
  | "zipmap" -> true
  | _ -> false

let instantiate_builtin_ty name = Hashtbl.find builtin_table name ()

let last xs = List.nth xs (List.length xs - 1)

(* cross-module variant registry: every defvariant (in a .lg or declared
   in an .lgi) registers here, so a requiring module sees the dependency's
   constructors for match exhaustiveness and emit *)
let all_variants : (string, vctor) Hashtbl.t = Hashtbl.create 16
let all_vtypes : (string, string list) Hashtbl.t = Hashtbl.create 8
let register_variant_mod ocaml_mod c sch nfields =
  Hashtbl.replace all_variants c { vc_ocaml = ocaml_mod ^ "." ^ String.capitalize_ascii (munge c); vc_scheme = sch; vc_nfields = nfields }

(* Locals carry unique binder ids. Global references and constructor
   lookups use munged names, so distinct source names must stay distinct. *)
let check_global_names tops =
  let values = Hashtbl.create 32 and types = Hashtbl.create 8 in
  let add names loc name =
    let emitted = munge name in
    match Hashtbl.find_opt names emitted with
    | Some prev when prev <> name ->
      type_error loc (Printf.sprintf "%s and %s both compile to %s" prev name emitted)
    | _ -> Hashtbl.replace names emitted name
  in
  List.iter (function
    | TDef d -> add values d.tloc d.tname
    | TFfi (loc, name, _, _, _, _) -> add values loc name
    | TExtern (loc, name) -> add types loc name
    | TVariant (loc, name, _, ctors, _) ->
      add types loc name;
      List.iter (fun (ctor, _) -> add values loc ctor) ctors
    | TEffect _ -> ()) tops

(* Instantiate constructor fields with the actual variant parameters,
   including parameters nested in a collection or tuple. *)
let variant_fields loc ty vc =
  match instantiate vc.vc_scheme with
  | TFun (fields, result) -> unify loc result ty; fields
  | _ -> []

(* Validate the entire value, including fields hidden behind a nominal
   type. Recursive types need a recursive codec, which dyn lacks. *)
let check_dynamic ~boxing loc ty =
  let reject t =
    type_error loc ("cannot convert " ^ string_of_ty t ^ " across the any boundary")
  in
  let rec visit seen t =
    match dimp t with
    | TVar _ -> seal t
    | TFun _ | TAtom _ -> reject t
    | TCon (name, _) ->
      if not boxing || List.mem name seen then reject t;
      (match Hashtbl.find_opt all_vtypes name with
       | None -> reject t
       | Some ctors ->
         List.iter (fun c ->
             let fields = variant_fields loc t (Hashtbl.find all_variants c) in
             List.iter (visit (name :: seen)) fields) ctors)
    | TList t | TSeq t | TOption t | TVec t | TSet t -> visit seen t
    | TMap (k, v) -> visit seen k; visit seen v
    | TTuple ts -> List.iter (visit seen) ts
    | _ -> ()
  in
  visit [] ty

(* Representation changes can also be implicit at a call boundary. *)
let rec check_conversion loc expected actual =
  let check = check_conversion loc in
  match dimp expected, dimp actual with
  | TAny, t -> check_dynamic ~boxing:true loc t
  | t, TAny -> check_dynamic ~boxing:false loc t
  | (TVec p | TList p | TSet p | TSeq p), (TVec a | TList a | TSet a | TSeq a)
  | TOption p, TOption a -> check p a
  | TMap (pk, pv), TMap (ak, av) -> check pk ak; check pv av
  | TTuple ps, TTuple ts when List.length ps = List.length ts -> List.iter2 check ps ts
  | TFun (ps, r), TFun (ts, t) when List.length ps = List.length ts ->
    List.iter2 check ts ps; check r t
  | _ -> ()

(* Defining a function is pure. Delay its binding until all its dependencies
   are available, keeping initializers and effects in their original order.
   Each slot is a run of functions before a non-function top-level form. *)
let order_declarations m declared =
  let slots = Hashtbl.create 32 and functions = ref [] and barriers = ref [] in
  let slot = ref 0 in
  List.iter (function
    | TDef d when d.tis_fn ->
      Hashtbl.add slots d.tname !slot;
      functions := (d, global_refs m.ocaml_name d.texpr) :: !functions
    | top ->
      barriers := top :: !barriers;
      incr slot;
      (match top with TDef d -> Hashtbl.add slots d.tname !slot | _ -> ())) m.tops;
  Hashtbl.iter (fun n (_, l) ->
    if not (Hashtbl.mem slots n) then
      type_error l ("missing definition for declared name " ^ n)) declared;
  let available n = Option.value (Hashtbl.find_opt slots n) ~default:0 in
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter (fun (d, deps) ->
      let old = available d.tname in
      let next = List.fold_left (fun at n -> max at (available n)) old deps in
      if next > old then (Hashtbl.replace slots d.tname next; changed := true))
      !functions
  done;
  let runs = Array.make (!slot + 1) [] in
  List.iter (fun (d, _) ->
    let i = available d.tname in
    runs.(i) <- TDef d :: runs.(i)) !functions;
  List.iteri (fun i top ->
    let check e =
      List.iter (fun n ->
        if available n > i then
          type_error e.loc ("initializer uses " ^ n ^ " before its dependencies are defined"))
        (global_refs m.ocaml_name e)
    in
    (match top with TDef d -> check d.texpr | TEffect e -> check e | _ -> ());
    runs.(i) <- runs.(i) @ [top]) (List.rev !barriers);
  m.tops <- List.concat (Array.to_list runs)

let rec infer_program (forms : form list) (mname : string) (path : string) (globals : globals) : modl =
  let m = { mname; ocaml_name = ocaml_mod_of_ns mname; mpath = path; requires = []; tops = []; effects = []; iface_only = false; uses_ctypes = false } in
  let variants = Hashtbl.create 16 and vtypes = Hashtbl.create 8 in
  Hashtbl.iter (Hashtbl.replace variants) all_variants;
  Hashtbl.iter (Hashtbl.replace vtypes) all_vtypes;
  let ctx = { modl = m; globals; env = []; self_results = []; implicits = []; mimplicits = ref []; externs = Hashtbl.create 7; declared = Hashtbl.create 7; variants; vtypes; multi_arity = Hashtbl.create 7; oaliases = ref []; orefes = ref [] } in
  List.iter (fun form ->
    try infer_top ctx form with Stack_overflow ->
      type_error (atom_loc form) "type inference exhausted the stack. Add a type annotation or split this definition") forms;
  check_global_names m.tops;
  if Hashtbl.length ctx.declared > 0 then order_declarations m ctx.declared;
  check_representations m;
  if !(ctx.mimplicits) <> [] then
    Hashtbl.replace module_implicits mname (List.rev !(ctx.mimplicits));
  m

and check_representations m =
  let walk = check_expr in
  List.iter
    (function TDef d -> walk d.texpr | TEffect e -> walk e | _ -> ())
    m.tops;
  List.iter walk m.effects

(* Resolve representation-sensitive operations after surrounding calls
   have constrained their arguments, before publishing a binding scheme. *)
and check_expr expr =
  let check_element expected arg = check_conversion arg.loc expected arg.ety in
  let rec walk e =
    match e.desc with
    | EBuiltin n ->
      Primitive.check_value e.loc n e.ety;
      (match Primitive.find n with
       | Some _ -> seal e.ety
       | None -> ());
      if not (value_builtin_ok n) then
        type_error e.loc (Printf.sprintf "%s cannot be used as a first-class value" n)
    | ECall (c, args) ->
      (match c.desc with
       | EBuiltin ("str" | "println" | "print" | "pr-str" | "join" | "name"
                  | "int" | "float" | "=" | "not=") ->
         List.iter (fun x -> seal x.ety) args
       | EBuiltin ("opt->map" | "opt->vec") ->
         (match args with
          | [x] -> (match dimp x.ety with
                    | TOption t -> check_conversion e.loc e.ety t
                    | _ -> assert false)
          | _ -> assert false)
       | EBuiltin (("assoc" | "conj") as op) ->
         (match args with
          | col :: xs ->
            (* The receiver of a recursive update may have been unknown
               until the initial call. Check the now-known element slots
               before subsequent uses can specialize an empty accumulator. *)
            let slot t x =
              (match dimp t, dimp x.ety with TVar _, TVar _ -> () | TVar _, _ -> seal t | _ -> ());
              check_element t x
            in
            (match dimp col.ety with
             | TVar _ | TAny -> seal col.ety; List.iter (slot TAny) xs
             | TMap (k, v) when op = "assoc" ->
               List.iteri (fun i x -> slot (if i mod 2 = 0 then k else v) x) xs
             | TVec t when op = "assoc" -> List.iter (slot t) (List.tl xs)
             | TVec t | TList t | TSet t | TSeq t -> List.iter (slot t) xs
             | _ -> ())
          | [] -> ())
       | EBuiltin n when Primitive.mem n ->
         List.iter (fun x -> match dimp x.ety with TVar _ -> seal x.ety | _ -> ()) args
       | EBuiltin _ -> ()
       | _ ->
         walk c;
         (match dimp c.ety with
          | TFun (ps, _) when List.length ps = List.length args ->
            List.iter2 check_element ps args
          | _ -> ()));
      List.iter walk args
    | EOCamlCall (c, oargs) ->
      walk c;
      List.iter (fun oa -> walk (oarg_expr oa)) oargs
    | EFun fn -> walk fn.body
    | EIf (c, t, x) -> walk c; walk t; walk x
    | EDo es | ETuple es -> List.iter walk es
    | EVecLit es | EListLit es | ESetLit es ->
      (match repr e.ety with
       | TVec t | TList t | TSet t -> List.iter (check_element t) es
       | _ -> ());
      List.iter walk es
    | EMapLit kes ->
      (match repr e.ety with
       | TMap (kt, vt) -> List.iter (fun (k, v) -> check_element kt k; check_element vt v) kes
       | _ -> ());
      List.iter (fun (k, v) -> walk k; walk v) kes
    | ELet (ps, b) -> List.iter (fun (_, i) -> walk i) ps; walk b
    | EMatchOpt (s, _, t, x) -> walk s; walk t; walk x
    | ETry (b', c, f) ->
      walk b';
      (match c with
       | Some (CatchAll (_, h) | CatchPat (_, _, h)) -> walk h
       | None -> ());
      (match f with Some fe -> walk fe | None -> ())
    | EVariant (s, _, _, t, x) -> walk s; walk t; walk x
    | EDynVec (s, _, t, x) | EDynMap (s, _, t, x) -> walk s; walk t; walk x
    | EBox a -> check_dynamic ~boxing:true e.loc a.ety; walk a
    | EUnbox (a, t) | EUnboxOpt (a, t) -> check_dynamic ~boxing:false e.loc t; walk a
    | EOpt (Some a) | EOcamlGet (a, _) -> walk a
    | _ -> ()
  in
  walk expr

and value_scheme ctx e =
  if is_value e then (check_expr e; generalize_in_ctx ctx e.ety)
  else mono e.ety

and infer_top ctx f =
  (* macro expansions arrive with hygiene-marked heads (def__hN); unmark the
     head symbol so `def`/`do`/... dispatch sees the original form. The
     marked name is kept for macro lookup so an expanded call still
     resolves in its macro's own module *)
  let orig_head = match f with List (_, Atom (_, Symbol s) :: _) -> s | _ -> "" in
  let f =
    match f with
    | List (l, Atom (_, Symbol s) :: rest) ->
      let s' = Macro.unmark s in
      if s' = s then f else List (l, Atom (l, Symbol s') :: rest)
    | _ -> f
  in
  match f with
  | List (l, Atom (_, Keyword "require") :: specs) -> List.iter (require_spec ctx l) specs
  | List (l, Atom (_, Symbol "ns") :: rest) -> parse_ns ctx l rest
  | List (_, Atom (_, Symbol "def") :: _) -> ctx.modl.tops <- ctx.modl.tops @ [ TDef (infer_def ctx f) ]
  | List (_, Atom (_, Symbol "defn") :: _) -> ctx.modl.tops <- ctx.modl.tops @ [ TDef (infer_defn ctx f) ]
  | List (l, Atom (_, Symbol "extern-type") :: [ Atom (_, Symbol n) ]) ->
    (* declares an opaque foreign handle type for this module *)
    if Hashtbl.mem ctx.externs n then type_error l ("duplicate extern-type " ^ n);
    Hashtbl.replace ctx.externs n ();
    ctx.modl.tops <- ctx.modl.tops @ [ TExtern (l, n) ]
  | List (l, Atom (_, Symbol "declare") :: [ declf ]) ->
    let n, ty =
      match declf with
      | Atom (_, Symbol n) -> (n, fresh_var ())
      | Meta (_, _, Atom (_, Symbol n)) as mf ->
        let _, ta, _ = split_meta ctx mf in
        (n, match ta with Some t -> t | None -> fresh_var ())
      | _ -> type_error l "declare expects a symbol"
    in
    Hashtbl.replace ctx.declared n (ty, l);
    register_global ctx n (mono ty) false
  | List (l, Atom (_, Symbol "defvariant") :: namef :: ctors0) ->
    let vdoc, ctors =
      match ctors0 with
      | Atom (_, Str d) :: cs -> (Some d, cs)
      | _ -> (None, ctors0)
    in
    let vname, params =
      match namef with
      | Atom (_, Symbol n) -> (n, [])
      | List (_, Atom (_, Symbol n) :: ps) ->
        (n, List.map
          (fun p -> match p with Atom (_, Symbol pp) -> pp | _ -> type_error l "variant params must be symbols")
          ps)
      | _ -> type_error l "defvariant expects a name or (name params...)"
    in
    let tbl = Hashtbl.create 7 in
    let tvars = List.map (fun p -> let t = fresh_var () in Hashtbl.replace tbl p t; t) params in
    let ret = TCon (vname, tvars) in
    let field_of = function
      | Vector (_, [| Atom (_, Symbol fnm); tf |]) -> (fnm, ty_of_form ~ctx ~tbl tf)
      | _ -> type_error l "variant fields must be [name type] vectors"
    in
    let parsed =
      List.map
        (fun c ->
          match c with
          | Atom (_, Symbol c) -> (c, [])
          | List (_, Atom (_, Symbol c) :: flds) -> (c, List.map field_of flds)
          | _ -> type_error l "malformed variant ctor (want name or (name [f ty]...))")
        ctors
    in
    List.iter
      (fun (c, flds) ->
        let ftys = List.map snd flds in
        let cty = (match ftys with [] -> ret | _ -> TFun (ftys, ret)) in
        let sch = generalize [] cty in
        register_global ctx c sch false;
        let vc = { vc_ocaml = ctx.modl.ocaml_name ^ "." ^ String.capitalize_ascii (munge c); vc_scheme = sch; vc_nfields = List.length ftys } in
        Hashtbl.replace ctx.variants c vc;
        Hashtbl.replace all_variants c vc)
      parsed;
    let cnames = List.map fst parsed in
    Hashtbl.replace ctx.vtypes vname cnames;
    Hashtbl.replace all_vtypes vname cnames;
    Hashtbl.replace all_type_mods vname ctx.modl.ocaml_name;
    ctx.modl.tops <- ctx.modl.tops @ [ TVariant (l, vname, tvars, parsed, vdoc) ]
  | List (l, Atom (_, Symbol "ffi") :: _) ->
    ctx.modl.tops <- ctx.modl.tops @ [ infer_ffi ctx l f ]
  | List (l, Atom (_, Symbol "defrecord") :: Atom (_, Symbol name) :: Vector (_, fields) :: _) ->
    (* (defrecord Point [x y]) — map-backed record: positional ctor
       `->Point` plus `Point?` predicate, fields keyed by same-name kw *)
    let flds =
      List.map
        (function Atom (_, Symbol s) -> s | _ -> type_error l "defrecord fields must be symbols")
        (Array.to_list fields)
    in
    let param_vec = Vector (l, Array.of_list (List.map (fun s -> Atom (l, Symbol s)) flds)) in
    let map_lit =
      Map (l, List.map (fun s -> (Atom (l, Keyword s), Atom (l, Symbol s))) flds)
    in
    let ctor =
      List (l, [ Atom (l, Symbol "defn"); Atom (l, Symbol ("->" ^ name));
                 param_vec; map_lit ])
    in
    let checks =
      List.map (fun s -> List (l, [ Atom (l, Symbol "contains?"); Atom (l, Symbol "v"); Atom (l, Keyword s) ])) flds
    in
    let v_ty =
      Meta (l, List (l, [ Atom (l, Symbol "map"); Atom (l, Symbol "keyword"); Atom (l, Symbol "any") ]),
            Atom (l, Symbol "v"))
    in
    let pred_body =
      List (l, Atom (l, Symbol "and") :: List (l, [ Atom (l, Symbol "map?"); Atom (l, Symbol "v") ]) :: checks)
    in
    let pred =
      List (l, [ Atom (l, Symbol "defn"); Atom (l, Symbol (name ^ "?"));
                 Vector (l, [| v_ty |]); pred_body ])
    in
    ctx.modl.tops <- ctx.modl.tops @ [ TDef (infer_defn ctx ctor); TDef (infer_defn ctx pred) ]
  | List (_, Atom (_, Symbol "defmacro") :: _) ->
    (try Macro.register_defmacro ctx.modl.mname f
     with Macro.Macro_error (l, msg) -> type_error l msg)
  | List (_, Atom (_, Symbol "do") :: body) ->
    (* top-level do: each element is a top-level form (macro expansion target) *)
    List.iter (infer_top ctx) body
  | List (l, Atom (_, Symbol h) :: args) ->
    let h =
      if orig_head <> "" && Macro.unmark orig_head <> orig_head && Macro.unmark orig_head = h
      then orig_head else h
    in
    (match macro_lookup ctx h with
     | Some fn ->
       let expanded =
         (try Macro.expand fn args l
          with Macro.Macro_error (l2, msg) -> type_error l2 msg)
       in
       infer_top ctx expanded
     | None -> ctx.modl.tops <- ctx.modl.tops @ [ TEffect (infer_expr ctx f) ])
  | _ -> ctx.modl.tops <- ctx.modl.tops @ [ TEffect (infer_expr ctx f) ]

and parse_ns ctx l rest =
  match rest with
  | Atom (_, Symbol _) :: clauses ->
    List.iter
      (fun c ->
        match c with
        | List (l, Atom (_, Keyword "require") :: specs) ->
          List.iter (require_spec ctx l) specs
        | _ -> type_error l "unsupported ns clause (only :require is supported)")
      clauses
  | _ -> type_error l "malformed ns form"

and require_spec ctx l spec =
  match spec with
  | Vector (_, els) when Array.length els >= 1 ->
    (match els.(0) with
     | Atom (_, Symbol ns)
       when String.length ns > 6 && String.sub ns 0 6 = "ocaml." ->
       require_ocaml ctx l ns els
     | Atom (_, Symbol ns) ->
       let rec opts i alias implicits =
         if i >= Array.length els then (alias, implicits)
         else
           match els.(i), (if i + 1 < Array.length els then Some els.(i + 1) else None) with
           | Atom (_, Keyword "as"), Some (Atom (_, Symbol a)) -> opts (i + 2) (Some a) implicits
           | Atom (_, Keyword "implicits"), Some (Atom (_, Bool b)) -> opts (i + 2) alias b
           | Atom (_, Keyword "implicits"), _ -> opts (i + 1) alias true
           | _ -> type_error l "unsupported :require option"
       in
       let alias, implicits = opts 1 None false in
       ctx.modl.requires <- ctx.modl.requires @ [ (Option.value ~default:ns alias, ns) ];
       (match implicits with
        | true ->
          (match Hashtbl.find_opt module_implicits ns with
           | Some entries ->
             List.iter
               (fun (n, k) ->
                 ctx.implicits <-
                   (k, fun () -> mk l k (EGlobal (ocaml_mod_of_ns ns, munge n, n)))
                   :: ctx.implicits)
               entries
           | None -> ())
        | false -> ())
     | _ -> type_error l "unsupported :require spec (want [ns] or [ns :as alias] :implicits true)")
  | _ -> type_error l "unsupported :require spec (want a vector)"

(* [ocaml.Mod :as a] / [ocaml.Mod :refer [f ...]] — alias/bare-name access
   to an OCaml module via its cmi. [ocaml.pkg/name] registers an ocamlfind
   package (cmi dirs + link line) and binds nothing. Native backends only. *)
and require_ocaml ctx l ns els =
  (match !(Ocaml_sig.backend) with
   | "ocaml" | "oxcaml" -> ()
   | b ->
     type_error l
       (Printf.sprintf "ocaml.* requires the native or oxcaml backend (--backend=%s)" b));
  let rest = String.sub ns 6 (String.length ns - 6) in
  (match String.index_opt rest '/' with
   | Some i ->
     let pkg = String.sub rest (i + 1) (String.length rest - i - 1) in
     (try Ocaml_sig.add_package pkg
      with Ocaml_sig.Unknown_package p ->
        type_error l (Printf.sprintf "ocamlfind: package %s not found" p))
   | None ->
     let modpath = rest in
     let alias =
       ref
         (match String.rindex_opt modpath '.' with
          | Some i -> String.sub modpath (i + 1) (String.length modpath - i - 1)
          | None -> modpath)
     in
     let rec opts i =
       if i < Array.length els then
         match els.(i), (if i + 1 < Array.length els then Some els.(i + 1) else None) with
         | Atom (_, Keyword "as"), Some (Atom (_, Symbol a)) -> alias := a; opts (i + 2)
         | Atom (_, Keyword "refer"), Some (Vector (_, rfs)) ->
           Array.iter
             (fun rf ->
               match rf with
               | Atom (_, Symbol n) -> ctx.orefes := (n, modpath) :: !(ctx.orefes)
               | _ -> type_error l "ocaml.* :refer expects a vector of symbols")
             rfs;
           opts (i + 2)
         | _ -> type_error l "unsupported ocaml.* :require option (want :as alias or :refer [f ...])"
     in
     opts 1;
     if List.mem_assoc !alias !(ctx.oaliases) || List.mem_assoc !alias ctx.modl.requires then
       type_error l (Printf.sprintf "duplicate require alias %s" !alias);
     ctx.oaliases := (!alias, modpath) :: !(ctx.oaliases))

and add_implicit ctx l name key =
  ctx.mimplicits := (name, key) :: !(ctx.mimplicits);
  ctx.implicits <-
    (key, fun () -> mk l key (EGlobal (ctx.modl.ocaml_name, munge name, name)))
    :: ctx.implicits


(* scan metadata for ^{:termination ..} / ^{:decreasing ..} — the measure
   expressions stay raw forms; the Lean emitter translates them against
   the function's parameter binders *)
and termination_ann f : form list option * string option =
  match f with
  | Meta (_, m, inner) ->
    let t0, d0 = termination_ann inner in
    (match m with
     | Map (_, kvs) ->
       let find key =
         List.find_map
           (fun (k, v) ->
             match k with
             | Atom (_, Keyword k2) when k2 = key -> Some v
             | _ -> None)
           kvs
       in
       let t =
         match find "termination" with
         | Some (Vector (_, es)) -> Some (Array.to_list es)
         | Some e -> Some [ e ]
         | None -> t0
       in
       let d =
         match find "decreasing" with
         | Some (Atom (_, Str s)) -> Some s
         | _ -> d0
       in
       (t, d)
     | _ -> (t0, d0))
  | _ -> (None, None)

and register_implicit ctx l name imp (top : topdef) =
  match imp with
  | None -> ()
  | Some key_ann ->
    let key = match key_ann with Some t -> t | None -> top.tsch.sty in
    top.timplicit <- Some key;
    add_implicit ctx l name key

and infer_def ctx f =
  let l = atom_loc f in
  match f with
  | List (_, _ :: namef :: rest) ->
    let name, mode_hint, ty_ann, rest, imp =
      match namef with
      | Atom (_, Symbol n) -> (n, None, None, rest, None)
      | Meta (_, _, Atom (_, Symbol n)) as mf ->
        let mh, ta, _ = split_meta ctx mf in
        (n, mh, ta, rest, implicit_ann ctx mf)
      | _ -> type_error l "def requires a name"
    in
    let doc, e = match rest with
      | [ e ] -> (None, e)
      | [ Atom (_, Str d); e ] -> (Some d, e)  (* docstring *)
      | _ -> type_error l "malformed def"
    in
    let texpr = infer_expr ctx e in
    Option.iter (fun (t, _) -> unify l t texpr.ety) (Hashtbl.find_opt ctx.declared name);
    (match ty_ann with Some t -> unify texpr.loc texpr.ety t | None -> ());
    (match imp with Some (Some t) -> unify texpr.loc texpr.ety t | _ -> ());
    check_expr texpr;
    let sch = if is_value texpr then generalize_in_ctx ctx texpr.ety else mono texpr.ety in
    let top = { tname = name; tloc = l; tsch = sch; texpr; tis_fn = false; tmode = (match mode_hint with Some m -> m | None -> Shared); timplicit = None; tdoc = doc; tterm = None; tdecr = None } in
    (* `(def f (fn [x & xs] ...))` keeps the fn's variadic flag so callers
       see the same `&` semantics as `defn` *)
    let variadic = match texpr.desc with EFun fn -> fn.variadic <> None | _ -> false in
    register_global ctx name sch variadic;
    register_implicit ctx l name imp top;
    top
  | _ -> type_error l "malformed def"

and infer_defn ctx f =
  let l = atom_loc f in
  match f with
  | List (_, _ :: namef :: rest) ->
    let name, mode_hint, ty_ann, imp, (tterm, tdecr) =
      match namef with
      | Atom (_, Symbol n) -> (n, None, None, None, (None, None))
      | Meta (_, _, Atom (_, Symbol n)) as mf ->
        let mh, ta, _ = split_meta ctx mf in
        (n, mh, ta, implicit_ann ctx mf, termination_ann mf)
      | _ -> type_error l "defn requires a name"
    in
    let doc, rest =
      match rest with
      | Atom (_, Str d) :: r -> (Some d, r)
      | r -> (None, r)
    in
    (* `defn f ^(fn [..] r) [args] body` — meta on the param vector *)
    let rest, ty_ann =
      match rest with
      | (Meta _ as mf) :: r ->
        let _, ta, inner = split_meta ctx mf in
        (inner :: r, (match ta with Some _ -> ta | None -> ty_ann))
      | r -> (r, ty_ann)
    in
    (match rest with
     | Vector (_, params) :: body ->
       (* allow self-recursion: bind name to a fresh var while the body is
          inferred, then unify it with the inferred fn type. When the name
          carries a `(declare ^T n)` forward type, self-calls see THAT type
          instead — otherwise a recursive call under option-join (e.g.
          `(if c (rec) ())`) folds the bare () into `option self_v` and
          self_v ~ option self_v occurs-fails before the declared type can
          constrain it. *)
       let saved = ctx.env and saved_imp = ctx.implicits in
       let self_v =
         match Hashtbl.find_opt ctx.declared name with
         | Some (dv, _) -> dv
         | None -> fresh_var ()
       in
       ctx.env <- (name, { vscheme = mono self_v; vkind = KGlobal (ctx.modl.ocaml_name, munge name); vvariadic = false }) :: ctx.env;
       (* apply a `(fn [t1 ..] r)` annotation to the param binders BEFORE the
          body is inferred, so `nth`/`conj`/`assoc` on an annotated param see
          its concrete collection type instead of guessing `seq` *)
       let hints =
         match ty_ann with
         | Some t ->
           (match repr t with
            | TFun (pts, _) -> List.map (fun t -> Some t) pts
            | _ -> [])
         | None -> []
       in
       let result =
         match Option.map repr ty_ann, repr self_v with
         | Some (TFun (_, r)), _ -> Some r
         | _, TFun (_, r) -> Some r
         | Some TUnit, _ -> Some TUnit
         | _ -> None
       in
       let fe = infer_fn ~hints ?result ctx l (Some name) params body in
       ctx.env <- saved; ctx.implicits <- saved_imp;
       unify l self_v fe.ety;
       (match ty_ann with
        | Some t ->
          (match repr t with
           | TFun _ -> unify l fe.ety t
           (* `^T` on a defn name with a non-fn type annotates the return —
              Clojure's (defn ^int f [x] …) convention *)
           | _ -> unify l (final_ret fe.ety) t)
        | None -> ());
       (match imp with Some (Some t) -> unify l fe.ety t | _ -> ());
       (* carry (implicit …) marks from the signature onto the stored
          scheme — unify is transparent over TImplicit so the inferred
          type alone would forget which params are implicit *)
       let sch_ty =
         match ty_ann with
         | Some t ->
           (match repr t, repr fe.ety with
            | TFun (sts, _), TFun (its, r) when List.length sts = List.length its ->
              TFun (List.map2
                      (fun st it -> match repr st with TImplicit _ -> TImplicit it | _ -> it)
                      sts its,
                    r)
            | _ -> fe.ety)
         | None -> fe.ety
       in
       check_expr fe;
       let sch = generalize_in_ctx ctx sch_ty in
       let variadic = match fe.desc with EFun fn -> fn.variadic <> None | _ -> false in
       let top = { tname = name; tloc = l; tsch = sch; texpr = fe; tis_fn = true; tmode = (match mode_hint with Some m -> m | None -> Shared); timplicit = None; tdoc = doc; tterm; tdecr } in
       register_global ctx name sch variadic;
       register_implicit ctx l name imp top;
       top
     | (List (_, Vector _ :: _) :: _) as rest when List.for_all (function List (_, Vector _ :: _) -> true | _ -> false) rest ->
       (* multi-arity: (defn f ([p] b) ([p p] b) ...)
          Each arity compiles to its own global `f__a<argc>`; calls to `f`
          are rewritten to the matching arity in infer_app_no_macro.
          Placeholder schemes are registered up-front so recursive calls
          dispatch before bodies are inferred. *)
       let arities =
         List.map
           (fun af ->
             match af with
             | List (al, Vector (_, ps) :: body) -> (al, ps, body)
             | _ -> type_error l "malformed arity")
           rest
       in
       let infos =
         List.map
           (fun (al, ps, body) ->
             let an = Printf.sprintf "%s__a%d" name (Array.length ps) in
             let ph = TFun (List.init (Array.length ps) (fun _ -> fresh_var ()), fresh_var ()) in
             register_global ctx an (mono ph) false;
             (al, ps, body, an, ph))
           arities
       in
       let tops =
         List.map
           (fun (al, ps, body, an, ph) ->
             let fe = infer_fn ctx al (Some an) ps body in
             unify al ph fe.ety;
             check_expr fe;
             { tname = an; tloc = al; tsch = generalize_in_ctx ctx fe.ety; texpr = fe; tdoc = doc;
               tis_fn = true; tmode = (match mode_hint with Some m -> m | None -> Shared); timplicit = None; tterm = None; tdecr = None })
           infos
       in
       List.iter (fun t -> register_global ctx t.tname t.tsch false) tops;
       (* `f` aliases the first arity: value use gets arity 1's type; direct
          calls are arity-rewritten. *)
       Hashtbl.replace ctx.multi_arity name ();
       Hashtbl.replace ctx.multi_arity (ctx.modl.mname ^ "/" ^ name) ();
       let first = List.hd tops in
       let alias_e = mk l first.texpr.ety (EGlobal (ctx.modl.ocaml_name, munge first.tname, first.tname)) in
       let alias = { tname = name; tloc = l; tsch = first.tsch; texpr = alias_e; tis_fn = false; tmode = Shared; timplicit = None; tdoc = doc; tterm = None; tdecr = None } in
       register_global ctx name alias.tsch false;
       ctx.modl.tops <- ctx.modl.tops @ (List.map (fun t -> TDef t) tops);
       alias
     | _ -> type_error l "malformed defn body (want [params] body or ([params] body)+)")
  | _ -> type_error l "malformed defn"


(* FFI: parse a keyword into a type. Scalars, (option <t>), collections,
   declared extern-types; :fn<...> callbacks are not yet supported. *)
and ffi_ty ctx l f : ty =
  let rec kw k =
    match String.index_opt k '<' with
    | None ->
      (match k with
       | "int" -> TInt | "float" -> TFloat | "bool" -> TBool | "char" -> TChar
       | "blob" -> TCon ("Stdlib.bytes", [])
       | "string" -> TString | "unit" -> TUnit | "keyword" -> TKeyword
       | "symbol" -> TSymbol | "any" -> TAny | "nil" -> TUnit
       | n when Hashtbl.mem ctx.externs n -> TCon (n, [])
       | n -> type_error l ("unknown ffi type :" ^ n))
    | Some i ->
      let head = String.sub k 0 i in
      let inner =
        if k.[String.length k - 1] <> '>' then type_error l ("malformed ffi type :" ^ k)
        else String.sub k (i + 1) (String.length k - i - 2)
      in
      let args = List.map kw (String.split_on_char ';' inner) in
      if List.mem (TCon ("Stdlib.bytes", [])) args then
        type_error l ":blob requires a direct argument or result";
      (match head, args with
       | "option", [ t ] -> TOption t
       | "vec", [ t ] -> TVec t
       | "list", [ t ] -> TList t
       | "seq", [ t ] -> TSeq t
       | "set", [ t ] -> TSet t
       | "atom", [ t ] -> TAtom t
       | "map", [ k2; v ] -> TMap (k2, v)
       | "fn", _ -> type_error l "ffi :fn<...> callbacks are not yet supported"
       | _ -> type_error l ("bad ffi type constructor :" ^ k))
  in
  match f with
  | Atom (_, Keyword k) -> kw k
  | _ -> type_error l "ffi expects a type keyword (:int, :option<int>, :reader, ...)"

(* static check that [t] can appear in an ffi signature *)
and ffi_check_closed l t =
  match repr t with
  | TVar _ -> type_error l "ffi signatures must be statically closed"
  | TAny -> type_error l "any cannot cross the FFI boundary (dyn is an internal repr)"
  | TImplicit _ -> type_error l "implicit params cannot cross the FFI boundary"
  | TTuple _ -> type_error l "tuple has no FFI mapping"
  | TList t | TVec t | TSet t | TAtom t | TOption t -> ffi_check_closed l t
  | TMap (a, b) -> ffi_check_closed l a; ffi_check_closed l b
  | TFun (a, r) -> List.iter (ffi_check_closed l) a; ffi_check_closed l r
  | _ -> ()

(* (ffi name [arg-tys] ret-ty {:ocaml "stub" | :native "sym" [:library p]}) *)
and infer_ffi ctx l f : top =
  match f with
  | List (_, _ :: namef :: Vector (_, argfs) :: retf :: optfs) ->
    let name, imp =
      match namef with
      | Atom (_, Symbol n) -> (n, None)
      | Meta (_, _, Atom (_, Symbol n)) as mf -> (n, implicit_ann ctx mf)
      | _ -> type_error l "ffi requires a name"
    in
    let args = List.map (ffi_ty ctx l) (Array.to_list argfs) in
    let ret = ffi_ty ctx l retf in
    List.iter (ffi_check_closed l) args;
    ffi_check_closed l ret;
    (match args with [ TUnit ] -> type_error l "explicit :unit argument — use []" | _ -> ());
    let sel, lib =
      let sel = ref None and lib = ref None and jsym = ref None in
      let jkind = ref JCall and jmodule = ref None and jscope = ref [] and jret = ref JDirect in
      List.iter
        (fun o ->
          match o with
          | Map (_, kvs) ->
            List.iter
              (fun (k, v) ->
                match k, v with
                | Atom (_, Keyword "ocaml"), Atom (_, Str s) -> sel := Some (FOcaml s)
                | Atom (_, Keyword "native"), Atom (_, Str s) -> sel := Some (FNative s)
                | Atom (_, Keyword "js"), Atom (_, Str s) -> jsym := Some s
                | Atom (_, Keyword "library"), Atom (_, Str s) -> lib := Some s
                | Atom (_, Keyword "kind"), Atom (_, Keyword k) ->
                  jkind := (match k with
                    | "call" -> JCall | "new" -> JNew | "send" -> JSend
                    | "get" -> JGet | "set" -> JSet
                    | _ -> type_error l "ffi :kind must be :call|:new|:send|:get|:set")
                | Atom (_, Keyword "module"), Atom (_, Str s) -> jmodule := Some s
                | Atom (_, Keyword "scope"), Vector (_, ss) ->
                  jscope := List.map (function Atom (_, Str s) -> s | _ -> type_error l ":scope wants strings") (Array.to_list ss)
                | Atom (_, Keyword "return"), Atom (_, Keyword k) ->
                  jret := (match k with
                    | "undefined" -> JUndefined | "null" -> JNull | "nullable" -> JNullable
                    | "direct" -> JDirect
                    | _ -> type_error l "ffi :return must be :undefined|:null|:nullable")
                | _ -> type_error l "unsupported ffi option (want :ocaml/:native/:js \"sym\", :library \"path\", :kind, :module, :scope, :return)")
              kvs
          | _ -> type_error l "ffi options must be a literal map")
        optfs;
      (match !sel, !jsym with
       | None, None -> type_error l "ffi requires a :ocaml, :native, or :js selector"
       | Some _, Some _ -> type_error l "ffi takes exactly one selector (:ocaml, :native, or :js)"
       | Some s, None -> (s, !lib)
       | None, Some s ->
         let sp = { jsym = s; jkind = !jkind; jmodule = !jmodule; jscope = !jscope; jret = !jret } in
         (FJs sp, !lib))
    in
    (match sel with
     | FOcaml _ ->
       if List.length args > 5 then type_error l "ffi :ocaml supports at most 5 arguments";
       if lib <> None then type_error l ":library does not apply to :ocaml ffi"
     | FNative _ ->
       if ret = TCon ("Stdlib.bytes", []) then
         type_error l ":native cannot return :blob without an ownership contract";
       ctx.modl.uses_ctypes <- true
     | FJs sp ->
       if List.mem (TCon ("Stdlib.bytes", [])) (ret :: args) then
         type_error l ":blob requires :ocaml or :native";
       if lib <> None then type_error l ":library does not apply to :js ffi";
       (match sp.jret with
        | JDirect -> ()
        | _ -> (match repr ret with TOption _ -> () | _ -> type_error l "ffi :return adapters require an :option result"));
       (match sp.jkind with
        | JGet -> if List.length args <> 1 then type_error l "ffi :get takes the receiver only"
        | JSet -> if List.length args <> 2 then type_error l "ffi :set takes receiver and value"
        | _ -> ()));
    let fty = TFun (args, ret) in
    register_global ctx name (mono fty) false;
    (match imp with
     | Some key_ann -> add_implicit ctx l name (match key_ann with Some t -> t | None -> fty)
     | None -> ());
    TFfi (l, name, args, ret, sel, lib)
  | _ -> type_error l "malformed ffi (want (ffi name [tys] ty {:ocaml|:native \"sym\"}))"

and register_global ctx name sch variadic =
  let tbl =
    match Hashtbl.find_opt ctx.globals ctx.modl.mname with
    | Some t -> t
    | None -> let t = Hashtbl.create 17 in Hashtbl.replace ctx.globals ctx.modl.mname t; t
  in
  Hashtbl.replace tbl name { gsch = sch; gvar = variadic; gexp = true }

and infer_fn ?(hints = []) ?result ctx l name params body : expr =
  let items = Array.to_list params in
  let rec split acc = function
    | [] -> (List.rev acc, None)
    | Atom (_, Symbol "&") :: Atom (_, Symbol r) :: [] -> (List.rev acc, Some r)
    | Atom (_, Symbol "&") :: [ Meta (_, _, Atom (_, Symbol r)) ] -> (List.rev acc, Some r)
    | x :: xs -> split (x :: acc) xs
  in
  let ps, variadic = split [] items in
  (* non-symbol params destructure into a temp + extra bindings; the
     destructured names see each other only inside the body *)
  let mk_param hint f =
    let _, ta, inner = split_meta ctx f in
    match inner with
    | Atom (_, Symbol s) ->
      let b = fresh_binder s in
      b.bty <- (match ta, hint with
                | Some t, _ -> t
                | None, Some t -> t
                | None, None -> fresh_var ());
      (match implicit_ann ctx f with
       | Some (Some t) -> b.bty <- TImplicit t
       | Some None -> b.bty <- TImplicit b.bty
       | None -> ());
      ((s, b), None)
    | (Vector _ | Map _) ->
      let b = fresh_binder "dp" in
      b.bty <- (match ta, hint with
                | Some t, _ -> t
                | None, Some t -> t
                | None, None -> fresh_var ());
      (("", b), Some (inner, b))
    | _ -> type_error l "fn params must be symbols or destructuring patterns"
  in
  let hint_at i = match List.nth_opt hints i with Some (Some t) -> Some t | _ -> None in
  let binders, destr_jobs = List.split (List.mapi (fun i p -> mk_param (hint_at i) p) ps) in
  let destr_jobs = List.filter_map (fun x -> x) destr_jobs in
  let vbinder =
    match variadic with
    | None -> None
    | Some s -> let b = fresh_binder s in b.bty <- TList (fresh_var ()); Some (s, b)
  in
  let saved = ctx.env and saved_imp = ctx.implicits in
  let saved_results = ctx.self_results in
  (* named fn self-binding: `(fn f ...) → f` refers to the fn itself *)
  let self_b =
    match name with
    | Some n ->
      let fb = fresh_binder n in
      let rest_ty = (match vbinder with Some (_, vb) -> [ vb.bty ] | None -> []) in
      let result = match result with Some t -> t | None -> fresh_var () in
      ctx.self_results <- result :: saved_results;
      fb.bty <- TFun (List.map (fun (_, p) -> p.bty) binders @ rest_ty, result);
      ctx.env <- (n, { vscheme = mono fb.bty; vkind = KLocal fb; vvariadic = false }) :: ctx.env;
      Some fb
    | None -> None
  in
  List.iter
    (fun (s, b) -> if s <> "" then ctx.env <- (s, { vscheme = mono b.bty; vkind = KLocal b; vvariadic = false }) :: ctx.env)
    binders;
  (match vbinder with
   | Some (s, b) -> ctx.env <- (s, { vscheme = mono b.bty; vkind = KLocal b; vvariadic = false }) :: ctx.env
   | None -> ());
  (* destructure jobs: each temp binder feeds bind_pattern, extending env *)
  let d_pairs =
    List.concat
      (List.map
         (fun (pat, tb) -> bind_pattern ctx l pat (mk l tb.bty (ELocal tb)))
         destr_jobs)
  in
  let body_es = List.map (infer_expr ctx) body in
  ctx.self_results <- saved_results;
  ctx.env <- saved; ctx.implicits <- saved_imp;
  let body_e =
    match body_es with
    | [] -> mk l TUnit ENil
    | [ e ] -> e
    | es -> mk l (last es).ety (EDo es)
  in
  let body_e = match d_pairs with [] -> body_e | _ -> mk l body_e.ety (ELet (d_pairs, body_e)) in
  let ptys = List.map (fun (_, b) -> b.bty) binders in
  let fty =
    match vbinder with
    | Some (_, vb) -> TFun (ptys @ [ vb.bty ], body_e.ety)
    | None -> TFun (ptys, body_e.ety)
  in
  (match self_b with Some fb -> unify l fb.bty fty | None -> ());
  mk l fty
    (EFun { fname = name; fself = self_b; params = List.map snd binders; variadic = (match vbinder with Some (_, b) -> Some b | None -> None); body = body_e; fescapes = false })

and infer_expr ctx f : expr =
  match f with
  | Atom (l, a) ->
    (match a with
     | Int i -> mk l TInt (EInt i)
     | Float x -> mk l TFloat (EFloat x)
     | Bool b -> mk l TBool (EBool b)
     | Char c -> mk l TChar (EChar c)
     | Str s -> mk l TString (EStr s)
     | Keyword k -> mk l TKeyword (EKeyword k)
     | Nil -> mk l TUnit ENil
     | Symbol "None" -> mk l (TOption (fresh_var ())) (EOpt None)
     | Symbol s ->
       let e = infer_symbol ctx l s in
       (match e.desc with
        | EBuiltin n when List.mem_assoc n core_functions -> infer_core ctx l n []
        | _ -> e))
  | Vector (l, items) ->
    let es = List.map (infer_expr ctx) (Array.to_list items) in
    let elem = fresh_var () in
    let het =
      try List.iter (fun e -> unify e.loc elem e.ety) es; false
      with Type_error _ | Err.E _ -> true
    in
    if het && !strict && not !strict_ok then
      type_error l "strict: heterogeneous literal requires ^any";
    mk l (TVec (if het then TAny else elem)) (EVecLit es)
  | Map (l, kvs) ->
    let kes = List.map (fun (k, v) -> (infer_expr ctx k, infer_expr ctx v)) kvs in
    let kt = fresh_var () and vt = fresh_var () in
    let het_k =
      try List.iter (fun (k, _) -> unify k.loc kt k.ety) kes; false
      with Type_error _ | Err.E _ -> true
    in
    let het_v =
      try List.iter (fun (_, v) -> unify v.loc vt v.ety) kes; false
      with Type_error _ | Err.E _ -> true
    in
    if (het_k || het_v) && !strict && not !strict_ok then
      type_error l "strict: heterogeneous literal requires ^any";
    mk l (TMap ((if het_k then TAny else kt), (if het_v then TAny else vt))) (EMapLit kes)
  | Set (l, items) ->
    let es = List.map (infer_expr ctx) items in
    let elem = fresh_var () in
    let het =
      try List.iter (fun e -> unify e.loc elem e.ety) es; false
      with Type_error _ | Err.E _ -> true
    in
    if het && !strict && not !strict_ok then
      type_error l "strict: heterogeneous literal requires ^any";
    mk l (TSet (if het then TAny else elem)) (ESetLit es)
  | Quote (l, qf) -> quote_to_expr l qf
  | Meta (l, _, inner) ->
    let _, ta0, _ = split_meta ctx f in
    let saved = !strict_ok in
    (match ta0 with Some t when strict_decl t -> strict_ok := true | _ -> ());
    let e = infer_expr ctx inner in
    strict_ok := saved;
    (match split_meta ctx f with
     | _, Some t, _ ->
       (match repr e.ety, repr t with
        | TAny, TAny -> e
        | TAny, c ->
          mk l t (EUnbox (e, c))
        | TOption TAny, TOption c ->
          mk l t (EUnboxOpt (e, c))
        | _, TAny ->
          (* ^any on a statically-typed value: widen to dyn via deep box;
             the inner expr keeps its concrete ety so emit can box it *)
          mk l t (EBox e)
        | _ -> unify e.loc e.ety t; e)
     | _ -> e)
  | List (l, items) -> infer_call ctx l items

(* variant ctor lookup: bare names consult the module's registry; an
   `ns/ctor` pattern resolves the alias to a module and matches on the
   ctor's emitted OCaml name (<Mod>.<Ctor>) *)
and find_variant ctx loc c =
  match String.index_opt c '/' with
  | None -> Hashtbl.find_opt ctx.variants c
  | Some i ->
    let ns = String.sub c 0 i and n = String.sub c (i + 1) (String.length c - i - 1) in
    match List.assoc_opt ns !(ctx.oaliases) with
    | Some path ->
      (match Ocaml_sig.lookup path n with
       | Some ([], _, rt, true) ->
         Some {vc_ocaml = path ^ "." ^ n; vc_scheme = mono rt; vc_nfields = 0}
       | _ -> type_error loc ("expected a nullary OCaml constructor: " ^ c))
    | None ->
      let target = match List.assoc_opt ns ctx.modl.requires with Some f -> f | None -> ns in
      let want = ocaml_mod_of_ns target ^ "." ^ String.capitalize_ascii (munge n) in
      Hashtbl.fold
        (fun _ vc acc -> match acc with Some _ -> acc | None -> if vc.vc_ocaml = want then Some vc else acc)
        ctx.variants None

and infer_symbol ctx l s : expr =
  (* hygiene: a marked symbol (x__h7) resolves as a local binder under its
     marked name only; if that misses, the *unmarked* name resolves globals
     and builtins but never the caller's locals — that is what makes
     defmacro hygienic. *)
  match lookup ctx.env s with
  | Some { vscheme = sch; vkind = KLocal b; _ } ->
    b.bused <- b.bused + 1;
    mk l (instantiate sch) (ELocal b)
  | _ ->
    let orig = Macro.unmark s in
    (match Macro.mark_origin s, String.index_opt orig '/' with
     | Some mns, None when mns <> ctx.modl.mname ->
       (* marked unqualified ref: prefer the macro's own module *)
       (match Hashtbl.find_opt ctx.globals mns with
        | Some tbl ->
          (match Hashtbl.find_opt tbl orig with
           | Some { gsch = sch; gexp = true; _ } ->
             mk l (instantiate sch) (EGlobal (ocaml_mod_of_ns mns, munge orig, orig))
           | _ -> resolve_unmarked ctx l orig)
        | None -> resolve_unmarked ctx l orig)
     | _ -> resolve_unmarked ctx l orig)

and resolve_unmarked ctx l s =
  match String.index_opt s '/' with
  | Some i when i > 0 ->
    let ns = String.sub s 0 i and n = String.sub s (i + 1) (String.length s - i - 1) in
    (match List.assoc_opt ns !(ctx.oaliases) with
     | Some modpath -> resolve_ocaml_value ctx l s modpath n
     | None ->
       let target = match List.assoc_opt ns ctx.modl.requires with Some full -> full | None -> ns in
       if target = ctx.modl.mname then infer_symbol ctx l n
       else if builtin_ns_member target n then mk l (instantiate_builtin_ty n) (EBuiltin n)
       else if List.mem target builtin_namespaces then
         type_error l (Printf.sprintf "unresolved symbol %s (no such builtin in %s)" s target)
       else (
         match Hashtbl.find_opt ctx.globals target with
         | Some tbl ->
           (match Hashtbl.find_opt tbl n with
            | Some { gsch = sch; gexp = true; _ } ->
              if Hashtbl.mem ctx.multi_arity (target ^ "/" ^ n) then
                type_error l (Printf.sprintf "%s is multi-arity — call it with a matching argument count" s)
              else mk l (instantiate sch) (EGlobal (ocaml_mod_of_ns target, munge n, s))
            | Some _ -> type_error l (Printf.sprintf "%s is not exported by module %s" s target)
            | None -> type_error l (Printf.sprintf "unresolved symbol %s (no such var in %s)" s target))
         | None -> type_error l (Printf.sprintf "unresolved symbol %s (module %s not loaded)" s target)))
  | _ ->
    (match lookup ctx.env s with
     | Some { vscheme = sch; vkind = KGlobal (m, n); _ } -> mk l (instantiate sch) (EGlobal (m, n, s))
     | Some { vkind = KBuiltin; _ } -> mk l (instantiate_builtin_ty s) (EBuiltin s)
     | _ ->
       (match Hashtbl.find_opt ctx.globals ctx.modl.mname with
        | Some tbl when Hashtbl.mem tbl s && Hashtbl.mem ctx.multi_arity s ->
          type_error l (Printf.sprintf "%s is multi-arity — call it with a matching argument count" s)
        | Some tbl when Hashtbl.mem tbl s ->
          (match Hashtbl.find_opt tbl s with
           | Some { gsch = sch; _ } -> mk l (instantiate sch) (EGlobal (ctx.modl.ocaml_name, munge s, s))
           | None -> unbound_err ctx l s)
        | _ ->
          (match List.assoc_opt s !(ctx.orefes) with
           | Some modpath -> resolve_ocaml_value ctx l s modpath s
           | None ->
             (match Hashtbl.find_opt builtin_table s with
              | Some _ when not (Hashtbl.mem builtin_ns s) ->
                mk l (instantiate_builtin_ty s) (EBuiltin s)
              | _ -> unbound_err ctx l s))))

and unbound_err ctx l s =
  (match Hashtbl.find_opt builtin_ns s with
   | Some ns ->
     Err.err l "E102" (Printf.sprintf "unresolved symbol %s" s)
       [ Printf.sprintf "did you mean `%s/%s`?" (String.sub ns 3 (String.length ns - 3)) s ]
   | None ->
  let cand =
    List.fold_left (fun acc (k,_) -> k :: acc) [] ctx.env
    @ (match Hashtbl.find_opt ctx.globals ctx.modl.mname with
       | Some tbl -> Hashtbl.fold (fun k _ acc -> k :: acc) tbl []
       | None -> [])
    @ Hashtbl.fold (fun k _ acc -> k :: acc) builtin_table []
  in
  (match Err.did_you_mean s cand with
   | Some m -> Err.err l "E102" (Printf.sprintf "unresolved symbol %s" s)
                 ["did you mean `" ^ m ^ "`?"]
   | None -> Err.err l "E102" (Printf.sprintf "unresolved symbol %s" s) []))

and quote_to_expr _l f : expr =
  let rec go f : expr =
    match f with
    | Atom (l, Int i) -> mk l TInt (EInt i)
    | Atom (l, Float x) -> mk l TFloat (EFloat x)
    | Atom (l, Bool b) -> mk l TBool (EBool b)
    | Atom (l, Char c) -> mk l TChar (EChar c)
    | Atom (l, Str s) -> mk l TString (EStr s)
    | Atom (l, Keyword k) -> mk l TKeyword (EKeyword k)
    | Atom (l, Symbol s) -> mk l TSymbol (ESymbol s)
    | Atom (l, Nil) -> mk l TAny ENil
    | Vector (l, items) ->
      let es = List.map go (Array.to_list items) in
      let elem = fresh_var () in
      let het =
        try List.iter (fun e -> unify e.loc elem e.ety) es; false
        with Type_error _ | Err.E _ -> true
      in
      mk l (TVec (if het then TAny else elem)) (EVecLit es)
    | List (l, items) ->
      let es = List.map go items in
      let elem = fresh_var () in
      let het =
        try List.iter (fun e -> unify e.loc elem e.ety) es; false
        with Type_error _ | Err.E _ -> true
      in
      mk l (TList (if het then TAny else elem)) (EListLit es)
    | Map (l, kvs) ->
      let kes = List.map (fun (k, v) -> (go k, go v)) kvs in
      let kt = fresh_var () and vt = fresh_var () in
      let het_k =
        try List.iter (fun (k, _) -> unify k.loc kt k.ety) kes; false
        with Type_error _ | Err.E _ -> true
      in
      let het_v =
        try List.iter (fun (_, v) -> unify v.loc vt v.ety) kes; false
        with Type_error _ | Err.E _ -> true
      in
      mk l (TMap ((if het_k then TAny else kt), (if het_v then TAny else vt))) (EMapLit kes)
    | Set (l, items) ->
      let es = List.map go items in
      let elem = fresh_var () in
      let het =
        try List.iter (fun e -> unify e.loc elem e.ety) es; false
        with Type_error _ | Err.E _ -> true
      in
      mk l (TSet (if het then TAny else elem)) (ESetLit es)
    | Meta (_, _, inner) | Quote (_, inner) -> go inner
  in
  go f

and desugar_thread l is_first f args =
  match args with
  | [] -> f
  | a :: rest ->
    let applied =
      match a with
      | List (l2, g :: gs) -> List (l2, if is_first then (g :: f :: gs) else (g :: gs) @ [ f ])
      | g -> List (l, [ g; f ])
    in
    desugar_thread l is_first applied rest

and infer_call ctx l items : expr =
  (* hygiene: unmark a marked head symbol so special forms inside a
     syntax-quoted template still dispatch as special forms. The original
     marked name is kept: if the head is not a special form it is restored
     for application dispatch so macro/global lookup sees the origin
     module recorded in the mark *)
  let orig_head = match items with Atom (_, Symbol s) :: _ -> s | _ -> "" in
  let items =
    match items with
    | Atom (lh, Symbol s) :: rest ->
      let s' = Macro.unmark s in
      if s' = s then items else Atom (lh, Symbol s') :: rest
    | _ -> items
  in
  match items with
  | [] -> mk l TUnit ENil (* `()` is unit; the empty list is `(list)`/`'()` *)
  | Atom (_, Symbol "if") :: [ c; t; e ] -> infer_if ctx l c t e
  | Atom (_, Symbol "if") :: [ c; t ] -> infer_if ctx l c t (Atom (l, Nil))
  | Atom (_, Symbol "do") :: body -> infer_do ctx l body
  | Atom (_, Symbol "when") :: c :: body ->
    infer_if ctx l c (List (l, Atom (l, Symbol "do") :: body)) (Atom (l, Nil))
  | Atom (_, Symbol "let") :: Vector (_, binds) :: body -> infer_let ctx l binds body
  | Atom (_, Symbol "fn") :: rest -> infer_fn_call ctx l rest
  | Atom (_, Symbol "and") :: args -> infer_and ctx l args
  | Atom (_, Symbol "or") :: args -> infer_or ctx l args
  | Atom (_, Symbol "cond") :: args -> infer_cond ctx l args
  | Atom (_, Symbol "->") :: x :: steps -> infer_expr ctx (desugar_thread l true x steps)
  | Atom (_, Symbol "->>") :: x :: steps -> infer_expr ctx (desugar_thread l false x steps)
  | Atom (_, Symbol "with-open") :: Vector (_, [| (Atom (_, Symbol name) as var); init; close |]) :: (_ :: _ as body)
      when name <> "_" ->
    let sym n = Atom (l, Symbol n) in
    let cleanup = List (l, [sym "finally"; List (l, [close; var])]) in
    let scoped = List (l, sym "try" :: body @ [cleanup]) in
    infer_let ctx l [|var; init|] [scoped]
  | Atom (_, Symbol "with-open") :: _ ->
    type_error l "with-open expects [name acquire close] and a body"
  | Atom (_, Symbol "try") :: forms -> infer_try ctx l forms
  | Atom (_, Symbol "match") :: scrut :: clauses -> infer_match ctx l scrut clauses
  | Atom (_, Symbol "case") :: scrut :: clauses ->
    (* (case x lit v lit v default) — literals become match patterns *)
    (match List.rev clauses with
     | dflt :: pairs ->
       let pairs = List.rev pairs in
       if List.length pairs mod 2 <> 0 then type_error l "case: literal/body pairs expected";
       let rec go = function
         | k :: v :: t -> k :: v :: go t
         | _ -> [] in
       infer_match ctx l scrut (go pairs @ [ Atom (l, Symbol "_"); dflt ])
     | [] -> type_error l "malformed case")
  | Atom (_, Symbol "Some") :: [ arg ] ->
    let e = infer_expr ctx arg in
    mk l (TOption e.ety) (EOpt (Some e))
  | Atom (_, Symbol "if-let") :: Vector (_, [| b; src |]) :: body -> infer_if_let ctx l b src body
  | Atom (_, Symbol "when-let") :: Vector (_, [| b; src |]) :: body ->
    infer_if_let ctx l b src [ List (l, Atom (l, Symbol "do") :: body); Atom (l, Nil) ]
  | Atom (_, Symbol "quote") :: [ qf ] -> quote_to_expr l qf
  | Atom (_, Keyword k) :: args ->
    (* (:k m) / (:k m default) *)
    let kw = mk l TKeyword (EKeyword k) in
    infer_special ctx l "kw-get" (mk l (fresh_var ()) (EBuiltin "kw-get"))
      (kw :: List.map (infer_expr ctx) args)
  | callee :: args ->
    let callee =
      match orig_head, callee with
      | oh, Atom (lh, Symbol s) when oh <> "" && Macro.unmark oh <> oh && Macro.unmark oh = s ->
        Atom (lh, Symbol oh)
      | _ -> callee
    in
    infer_app ctx l callee args

and join_branches ctx l a b =
  (* a unit branch collapsing into an option's `None` must still run its
     side effects (`(if c x (println y))` can't drop the print) — sequence
     it before the literal None. Literal `nil`/`()` has no effects and
     stays a bare None. *)
  let unit_to_none ty e =
    match e.desc with
    | ENil | EOpt None -> mk e.loc ty (EOpt None)
    | _ -> mk e.loc ty (EDo [ e; mk e.loc ty (EOpt None) ])
  in
  (* Recursive calls share their result variable with the enclosing
     function. Wrapping it here would equate r with option r. A fresh
     host result independent of all arguments can also be specialized. *)
  let can_be_unit v e =
    List.exists (fun t -> match repr t with TVar r -> r.id = v.id | _ -> false) ctx.self_results
    || match e.desc with
       | ECall ({desc = EBuiltin "throw"; _}, _) -> true
       | EOCamlCall (f, _) ->
         (match repr f.ety with
          | TFun (ps, _) -> not (List.exists (occurs v) ps)
          | _ -> false)
       | _ -> false
  in
  match repr a.ety, repr b.ety with
  | TAny, TAny -> (TAny, a, b)
  | TAny, _ -> (TAny, a, mk b.loc TAny (EBox b))
  | _, TAny -> (TAny, mk a.loc TAny (EBox a), b)
  (* `nil` (unit) against a concrete type widens to option — `(if c x
     nil)` is `(option <t>)`, wrapped as `Some`/`None` at emit. Unit on
     BOTH sides stays unit (e.g. `(if c (pass) (fail))`). *)
  | TUnit, TVar v when can_be_unit v b -> unify l b.ety TUnit; (TUnit, a, b)
  | TVar v, TUnit when can_be_unit v a -> unify l a.ety TUnit; (TUnit, a, b)
  | (TSeq _ as t), _ | _, (TSeq _ as t)
      when (match a.desc, b.desc with
            | (EVecLit [] | EListLit []), _ | _, (EVecLit [] | EListLit []) -> true
            | _ -> false) ->
    unify l a.ety b.ety; (t, a, b)
  | TUnit, TUnit -> (TUnit, a, b)
  | TOption _, TUnit -> (a.ety, a, unit_to_none a.ety b)
  | TUnit, TOption _ -> (b.ety, unit_to_none b.ety a, b)
  | TUnit, _ -> let ot = TOption b.ety in (ot, unit_to_none ot a, mk b.loc ot (EOpt (Some b)))
  | _, TUnit -> let ot = TOption a.ety in (ot, mk a.loc ot (EOpt (Some a)), unit_to_none ot b)
  | _ -> unify l a.ety b.ety; (a.ety, a, b)

and infer_if ctx l c t e =
  let ce = infer_expr ctx c in
  (* `any` conditions use dyn truthiness (emit wraps in dyn_truthy);
     any other concrete type is statically truthy; unbound vars get bool *)
  (match repr ce.ety with TAny -> () | TVar _ -> unify ce.loc ce.ety TBool
   | TUnit ->
     type_error ce.loc "unit is not a valid condition — use a bool, or match on (option T)"
   | _ -> ());
  let te = infer_expr ctx t and ee = infer_expr ctx e in
  let ret, te, ee = join_branches ctx l te ee in
  mk l ret (EIf (ce, te, ee))

and infer_do ctx l body =
  let es = List.map (infer_expr ctx) body in
  match es with [] -> mk l TUnit ENil | _ -> mk l (last es).ety (EDo es)

(* Destructuring: a binding pattern is a symbol, a vector `[p ..]` whose
   elements destructure by index, or a map `{ :keys [..] :as s :or {..} |
   (:kw p) }`. bind_pattern appends (temp/elem) binder pairs and registers
   names in ctx.env. *)
and bind_pattern ?key_source ctx l pat rhs : (binder * expr) list =
  let mh, ta, inner = split_meta ctx pat in
  (* mode hints are topdef-only — silently dropping them on binders was
     a spec hole, so reject loudly *)
  (match mh with
   | Some _ -> type_error l "mode hints (:local/:owned/:shared) are topdef-only"
   | None -> ());
  let bind_one b rhs =
    (match ta with Some t -> unify l rhs.ety t | None -> ());
    b.bty <- rhs.ety;
    b.blit <- is_lit rhs;
    [(b, rhs)]
  in
  let bind_sym s rhs =
    let b = fresh_binder s in
    let pair = bind_one b rhs in
    let sch = value_scheme ctx rhs in
    ctx.env <- (s, { vscheme = sch; vkind = KLocal b; vvariadic = false }) :: ctx.env;
    (match implicit_ann ctx pat with
     | Some key_ann ->
       let key = match key_ann with Some t -> t | None -> b.bty in
       ctx.implicits <- (key, fun () -> mk rhs.loc key (ELocal b)) :: ctx.implicits
     | None -> ());
    pair
  in
  match inner with
  | Atom (sl, Symbol "&") -> type_error sl "'&' cannot be bound — it marks doc-only keys ({... & [k]})"
  | Atom (_, Symbol s) -> bind_sym s rhs
  | Atom (_, Nil) -> []  (* nil pattern binds nothing *)
  | Vector (vl, items) ->
    let rhs =
      match repr rhs.ety with
      | TAny -> mk vl (TVec TAny) (EUnbox (rhs, TVec TAny))
      | _ -> rhs
    in
    let tmp = fresh_binder "dv" in
    tmp.bty <- rhs.ety;
    let el = fresh_var () in
    unify vl rhs.ety (TVec el);
    let tmp_e = mk vl rhs.ety (ELocal tmp) in
    (* an empty [] pattern binds nothing — skip the scrutinee temp or the
       emitted `let` trips warning 26 *)
    (match Array.to_list items with
     | [] -> []
     | pats ->
       (* `[p1 .. pn & r]` — `&` is not a pattern: it splits positional
          destructure from a rest binder receiving `(drop n v)` *)
       let pats, rest =
         let rec go acc = function
           | Atom (_, Symbol "&") :: tl ->
             (match tl with
              | [ Atom (_, Symbol s) ] -> (List.rev acc, Some s)
              | _ -> type_error vl "let: '&' must be followed by a single symbol")
           | x :: xs -> go (x :: acc) xs
           | [] -> (List.rev acc, None)
         in
         go [] pats
       in
       (tmp, rhs)
       :: List.concat
            (List.mapi
               (fun i p ->
                 let ith =
                   mk vl el
                     (ECall (mk vl (TFun ([ TVec el; TInt ], el)) (EBuiltin "nth"),
                             [ tmp_e; mk vl TInt (EInt i) ]))
                 in
                 bind_pattern ctx vl p ith)
               pats)
       @ (match rest with
          | None -> []
          | Some s ->
            let tail =
              mk vl (TSeq el)
                (ECall (mk vl (TFun ([ TInt; TVec el ], TSeq el)) (EBuiltin "drop"),
                        [ mk vl TInt (EInt (List.length pats)); tmp_e ]))
            in
            bind_pattern ctx vl (Atom (vl, Symbol s)) tail))
  | Map (ml, kvs) ->
    (* seq values coerce to a map first, per Clojure
       `seq-to-map-for-destructuring`: empty -> {}, single element ->
       first (a map), otherwise alternating [k v] pairs. `any` values
       get the same treatment inside `as_map` at runtime. *)
    let rhs =
      match repr rhs.ety with
      | TAny -> mk ml (TMap (TAny, TAny)) (EUnbox (rhs, TMap (TAny, TAny)))
      | TSeq el | TList el ->
        (match repr el with
         | TVec _ | TTuple [ _; _ ] | TAny ->
           mk ml (TMap (TAny, TAny))
             (ECall (mk ml (TFun ([ rhs.ety ], TMap (TAny, TAny))) (EBuiltin "seq->map"), [ rhs ]))
         | _ -> type_error ml "map destructure on a seq requires [k v] pair elements")
      | _ -> rhs
    in
    let tmp = fresh_binder "dm" in
    tmp.bty <- rhs.ety;
    let tmp_e = mk ml rhs.ety (ELocal tmp) in
    (* map-level directives *)
    let floc = function
      | Atom (fl, _) | List (fl, _) | Vector (fl, _) | Map (fl, _) | Set (fl, _)
      | Meta (fl, _, _) | Quote (fl, _) -> fl
    in
    let dir_sym name =
      List.find_map
        (fun (k, v) ->
          match k, v with
          | Atom (_, Keyword n), Atom (_, Symbol s) when n = name -> Some s
          | Atom (_, Keyword n), _ when n = name ->
            type_error (floc v) (Printf.sprintf ":%s expects a symbol" name)
          | _ -> None)
        kvs
    in
    let select_sym = dir_sym "select"
    and all_sym = dir_sym "all"
    and excess_sym = dir_sym "excess"
    and missing_sym = dir_sym "missing" in
    let or_defaults =
      (* every :or directive contributes its pairs (Clojure accepts several
         :or maps; later duplicate keys are first-come-wins in the lookups) *)
      List.concat_map
        (fun (k, v) ->
          match k, v with
          | Atom (_, Keyword "or"), Map (_, ds) -> ds
          | Atom (_, Keyword "or"), f -> type_error (floc f) ":or expects a map"
          | _ -> [])
        kvs
    in
    (* each default is evaluated once into a temp (Clojure binds all of
       them before the map itself); uses see `ELocal gdef` *)
    let gdefs =
      List.map
        (fun (dk, df) ->
          let de = infer_expr ctx df in
          let b = fresh_binder "_df" in
          b.bty <- de.ety;
          (dk, de, b))
        or_defaults
    in
    let default_local sn =
      List.find_map
        (fun (dk, de, b) ->
          match dk with
          | Atom (_, Symbol k) when k = sn -> Some (mk ml de.ety (ELocal b))
          | _ -> None)
        gdefs
    in
    let default_key disp =
      List.find_map
        (fun (dk, de, b) ->
          match dk with
          | Atom (_, Keyword k) when ":" ^ k = disp -> Some (mk ml de.ety (ELocal b))
          | Atom (_, Str s) when "\"" ^ s ^ "\"" = disp -> Some (mk ml de.ety (ELocal b))
          | _ -> None)
        gdefs
    in
    (* namespaced symbols: `:ns/keys [a]` -> key :ns/a; `ns/name` entry ->
       key :ns/name bound to local `name` *)
    let local_name sn =
      match String.rindex_opt sn '/' with
      | Some i -> String.sub sn (i + 1) (String.length sn - i - 1)
      | None -> sn
    in
    let sym_ns sn =
      match String.rindex_opt sn '/' with
      | Some i -> Some (String.sub sn 0 i)
      | None -> None
    in
    (* (:kw m) / (get m "s") / (get m 's), optional default *)
    let kw_get kw def =
      let kw_e = mk ml TKeyword (EKeyword kw) in
      let vt = fresh_var () in
      unify ml rhs.ety (TMap (TKeyword, vt));
      match def with
      | Some df ->
        (* Clojure's :or entries are independent per-key defaults, not a
           shared dict: widen a free value type to dyn so mixed-type
           defaults coexist. A concrete value type keeps the E101. *)
        (match repr vt with TVar _ -> unify ml vt TAny | _ -> ());
        unify ml df.ety vt;
        mk ml vt (ECall (mk ml (TFun ([ TKeyword; TMap (TKeyword, vt); vt ], vt)) (EBuiltin "kw-get"), [ kw_e; tmp_e; df ]))
      | None ->
        mk ml (TOption vt) (ECall (mk ml (TFun ([ TKeyword; TMap (TKeyword, vt) ], TOption vt)) (EBuiltin "kw-get"), [ kw_e; tmp_e ]))
    in
    let str_get skey def =
      let sk_e = mk ml TString (EStr skey) in
      let vt = fresh_var () in
      unify ml rhs.ety (TMap (TString, vt));
      match def with
      | Some df ->
        (match repr vt with TVar _ -> unify ml vt TAny | _ -> ());
        unify ml df.ety vt;
        mk ml vt (ECall (mk ml (TFun ([ TString; TMap (TString, vt); vt ], vt)) (EBuiltin "get"), [ tmp_e; sk_e; df ]))
      | None ->
        mk ml (TOption vt) (ECall (mk ml (TFun ([ TString; TMap (TString, vt) ], TOption vt)) (EBuiltin "get"), [ tmp_e; sk_e ]))
    in
    let sym_get skey def =
      let sk_e = mk ml TSymbol (ESymbol skey) in
      let vt = fresh_var () in
      unify ml rhs.ety (TMap (TSymbol, vt));
      match def with
      | Some df ->
        (match repr vt with TVar _ -> unify ml vt TAny | _ -> ());
        unify ml df.ety vt;
        mk ml vt (ECall (mk ml (TFun ([ TSymbol; TMap (TSymbol, vt); vt ], vt)) (EBuiltin "get"), [ tmp_e; sk_e; df ]))
      | None ->
        mk ml (TOption vt) (ECall (mk ml (TFun ([ TSymbol; TMap (TSymbol, vt) ], TOption vt)) (EBuiltin "get"), [ tmp_e; sk_e ]))
    in
    (* A match may bind the literal to a local. Inspect the original
       expression for diagnostics and use rhs for all runtime lookups. *)
    let keyset =
      match (Option.value key_source ~default:rhs).desc with
      | EMapLit es ->
        Some
          (List.filter_map
             (fun (k, _) ->
               match k.desc with
               | EKeyword s -> Some (":" ^ s)
               | EStr s -> Some ("\"" ^ s ^ "\"")
               | ESymbol s -> Some ("'" ^ s)
               | _ -> None)
             es)
      | _ -> None
    in
    let miss_check sl disp =
      match keyset with
      | Some ks when not (List.mem disp ks) ->
        (match Err.did_you_mean disp ks with
         | Some sug ->
           Err.err sl "E101" (Printf.sprintf "missing required key %s" disp)
             [ "did you mean " ^ sug ^ "?" ]
         | None -> Err.err sl "E101" (Printf.sprintf "missing required key %s" disp) [])
      | _ -> ()
    in
    let req_get kty ke =
      let vt = fresh_var () in
      unify ml rhs.ety (TMap (kty, vt));
      mk ml vt
        (ECall (mk ml (TFun ([ TMap (kty, vt); kty ], vt)) (EBuiltin "req!"), [ tmp_e; ke ]))
    in
    (* bookkeeping for :select/:all/:excess/:missing *)
    let sel_keys = ref [] in
    let b2k = Hashtbl.create 8 in
    let mkt = fresh_var () in
    let miss_cur : binder option ref = ref None in
    let subsel = ref [] and suba = ref [] and subex = ref [] and submiss = ref [] in
    (* soft check under :missing: `(get m k)` -> option; on None the key
       lands in the missing map with a `()` value (Clojure uses nil) *)
    let soft_req kty ke =
      let vt = fresh_var () in
      unify ml rhs.ety (TMap (kty, vt));
      unify ml mkt kty;
      let init, prev_e =
        match !miss_cur with
        | Some b -> [], mk ml (TMap (mkt, TUnit)) (ELocal b)
        | None ->
          let b0 = fresh_binder "_m" in
          b0.bty <- TMap (mkt, TUnit);
          miss_cur := Some b0;
          ( [ (b0, mk ml (TMap (mkt, TUnit)) (EMapLit [])) ]
          , mk ml (TMap (mkt, TUnit)) (ELocal b0) )
      in
      let gt = fresh_binder "_gt" in
      gt.bty <- TOption vt;
      let get_e =
        mk ml (TOption vt)
          (ECall (mk ml (TFun ([ TMap (kty, vt); kty ], TOption vt)) (EBuiltin "get"), [ tmp_e; ke ]))
      in
      let gt_e = mk ml (TOption vt) (ELocal gt) in
      let mn = fresh_binder "_m" in
      mn.bty <- TMap (mkt, TUnit);
      let has =
        mk ml TBool
          (ECall (mk ml (TFun ([ TOption vt ], TBool)) (EBuiltin "some?"), [ gt_e ]))
      in
      let upd =
        mk ml (TMap (mkt, TUnit))
          (ECall
             ( mk ml (TFun ([ TMap (mkt, TUnit); mkt; TUnit ], TMap (mkt, TUnit))) (EBuiltin "assoc")
             , [ prev_e; ke; mk ml TUnit ENil ] ))
      in
      let upd_e = mk ml (TMap (mkt, TUnit)) (EIf (has, prev_e, upd)) in
      miss_cur := Some mn;
      (init @ [ (gt, get_e); (mn, upd_e) ], gt_e)
    in
    (* nested sub-patterns: `{{:keys [a]} :sub}` — the (get m :sub)
       result is (option vt); a missing key destructures against {}
       (Clojure: nil destructures to nil bindings), a present one
       coerces via as_map/as_vec so dyn seqs fold too *)
    let nest_wrap pat ge =
      match pat with
      | Map _ ->
        (match repr ge.ety with
         | TOption _ ->
           let kt = fresh_var () and vt = fresh_var () in
           mk ml (TMap (kt, vt))
             (ECall (mk ml (TFun ([ ge.ety ], TMap (kt, vt))) (EBuiltin "opt->map"), [ ge ]))
         | _ -> ge)
      | Vector _ | List _ ->
        (match repr ge.ety with
         | TOption _ ->
           let el = fresh_var () in
           mk ml (TVec el)
             (ECall (mk ml (TFun ([ ge.ety ], TVec el)) (EBuiltin "opt->vec"), [ ge ]))
         | _ -> ge)
      | _ -> ge
    in
    (* Clojure push1: bind `pat` to the value at key `ke`; req = `!` *)
    let push1 sl pat kty ke disp req getfn =
      sel_keys := ke :: !sel_keys;
      (match pat with
       | Atom (_, Symbol s) -> Hashtbl.replace b2k (local_name s) ke
       | _ -> ());
      (* namespaced binding symbols localize to their name part:
         `:keys [ns/name]` / `{ns/x :k}` bind `name`, not `ns/name` *)
      let pat =
        match pat with
        | Atom (pl, Symbol s) -> Atom (pl, Symbol (local_name s))
        | _ -> pat
      in
      let dl =
        match pat with
        | Atom (_, Symbol s) -> default_local (local_name s)
        | _ ->
          (* key-named :or default for non-symbol patterns:
             `{:q [x y] :or {q [..]}}` looks up `q` *)
          let n = String.length disp in
          (match disp.[0] with
           | ':' -> default_local (String.sub disp 1 (n - 1))
           | '"' | '\'' -> default_local (String.sub disp 1 (n - 2))
           | _ -> None)
      in
      let dk = default_key disp in
      match dl, dk with
      | Some _, Some _ ->
        type_error sl (Printf.sprintf "Multiple :or defaults for same key: %s" disp)
      | Some de, _ | _, Some de ->
        if req then
          type_error sl
            (Printf.sprintf "Can't supply default value for required key: %s" disp)
        else bind_pattern ctx sl pat (nest_wrap pat (getfn (Some de)))
      | None, None ->
        if req then
          (match missing_sym with
           | Some _ ->
             let aux, ge = soft_req kty ke in
             aux @ bind_pattern ctx sl pat (nest_wrap pat ge)
           | None ->
             miss_check sl disp;
             bind_pattern ctx sl pat (req_get kty ke))
        else bind_pattern ctx sl pat (nest_wrap pat (getfn None))
    in
    (* one :keys-style directive vector; pre-& entries bind, post-&
       entries are doc keys (checked under `!`, never bound) *)
    let keys_walk ns dir req kty key_e disp getfn items =
      let rec go acc preamp = function
        | [] -> List.rev acc
        | Atom (sl, Symbol "&") :: rest ->
          if not preamp then
            type_error sl (Printf.sprintf "& can only appear once in :%s" dir);
          go acc false rest
        | f :: rest ->
          if not preamp then begin
            let ke, d =
              match f, kty with
              | Atom (sl, Keyword s), TKeyword ->
                let k = match ns with Some n -> n ^ "/" ^ s | None -> s in
                mk sl TKeyword (EKeyword k), ":" ^ k
              | Atom (sl, Str s), TString -> mk sl TString (EStr s), "\"" ^ s ^ "\""
              | Atom (sl, Symbol s), TSymbol -> mk sl TSymbol (ESymbol s), "'" ^ s
              | Atom (_, Symbol s), _ ->
                type_error (floc f)
                  (Printf.sprintf "'%s' - binding symbols can only appear before '&', use keys after" s)
              | _ -> type_error (floc f) "& entries must be keys (keyword/string/symbol)"
            in
            sel_keys := ke :: !sel_keys;
            if req then begin
              match missing_sym with
              | Some _ ->
                let aux, ge = soft_req kty ke in
                let gb = fresh_binder "_dc" in
                gb.bty <- ge.ety;
                go (List.rev_append aux ((gb, ge) :: acc)) false rest
              | None ->
                miss_check (floc f) d;
                let gb = fresh_binder "_dc" in
                let e = req_get kty ke in
                gb.bty <- e.ety;
                go ((gb, e) :: acc) false rest
            end
            else go acc false rest
          end
          else
            (match f with
             | Atom (sl, Symbol sn) ->
               let ln = local_name sn in
               let kn =
                 match ns, sym_ns sn with
                 | Some dn, None -> dn ^ "/" ^ ln
                 | _ -> sn
               in
               let ke = key_e sl kn in
               go (List.rev_append (push1 sl f kty ke (disp kn) req (getfn kn)) acc) preamp rest
             | _ -> type_error (floc f) (Printf.sprintf ":%s entries must be symbols" dir))
      in
      go [] true (Array.to_list items)
    in
    (* nested propagation: when an outer :select/:all/:excess/:missing is
       set, inject the directive into sub-map patterns lacking it so
       their result maps merge outward; a sub that already has one
       contributes that user-named binding instead *)
    let sub_n = ref 0 in
    let inject_dirs pf =
      match pf with
      | Map (sml, skvs)
        when select_sym <> None || all_sym <> None || excess_sym <> None || missing_sym <> None ->
        let sub_dir n =
          List.find_map
            (fun (k, v) ->
              match k, v with
              | Atom (_, Keyword x), Atom (_, Symbol s) when x = n -> Some s
              | _ -> None)
            skvs
        in
        let want =
          List.concat
            [ (match select_sym with Some _ -> [ "select" ] | _ -> [])
            ; (match all_sym with Some _ -> [ "all" ] | _ -> [])
            ; (match excess_sym with Some _ -> [ "excess" ] | _ -> [])
            ; (match missing_sym with Some _ -> [ "missing" ] | _ -> [])
            ]
        in
        let injected =
          List.map
            (fun n ->
              match sub_dir n with
              | Some s -> (n, s, false)
              | None ->
                incr sub_n; (n, Printf.sprintf "_sub_%d" !sub_n, true))
            want
        in
        ( Map
            ( sml
            , skvs
              @ List.map
                  (fun (n, un, add) ->
                    if add then (Atom (sml, Keyword n), Atom (sml, Symbol un))
                    else (Atom (sml, Keyword n), Atom (sml, Symbol un)))
                  injected )
        , List.map (fun (n, un, _) -> (n, un)) injected )
      | _ -> pf, []
    in
    let merge2 a b =
      let kt = fresh_var () and vt = fresh_var () in
      unify ml a.ety (TMap (kt, vt));
      unify ml b.ety (TMap (kt, vt));
      mk ml (TMap (kt, vt))
        (ECall (mk ml (TFun ([ TMap (kt, vt); TMap (kt, vt) ], TMap (kt, vt))) (EBuiltin "merge"), [ a; b ]))
    in
    let map_amp = ref 0 in
    (* entry normalization shared by the dispatch below and the
       unknown-directive fallthrough: Clojure's canonical direction is
       `{bf :k}` (pattern left, key right); `{:k bf}` / `{"s" bf}` are
       kept for compatibility *)
    let entry kf pf =
      let patf, keyf =
        match kf, pf with
        | (Atom (_, Symbol _) | Map _ | Vector _ | List _), _ -> (kf, pf)
        | (Atom (_, Keyword _) | Atom (_, Str _)), _ -> (pf, kf)
        | _ -> type_error l "unsupported map destructuring entry"
      in
      let kty, ke, disp, getf =
        match keyf with
        | Atom (sl, Keyword k) -> TKeyword, mk sl TKeyword (EKeyword k), ":" ^ k, kw_get k
        | Atom (sl, Str k) -> TString, mk sl TString (EStr k), "\"" ^ k ^ "\"", str_get k
        | Atom (sl, Symbol k) -> TSymbol, mk sl TSymbol (ESymbol k), "'" ^ k, sym_get k
        | _ -> type_error (floc keyf) "map destructuring key must be a keyword/string/symbol"
      in
      let pf', injected = inject_dirs patf in
      let pairs = push1 ml pf' kty ke disp false getf in
      List.iter
        (fun (n, un) ->
          match List.find_opt (fun (b, _) -> b.bname = un) pairs with
          | Some (b, _) ->
            let le = mk ml b.bty (ELocal b) in
            (match n with
             | "select" -> subsel := (ke, le) :: !subsel
             | "all" -> suba := (ke, le) :: !suba
             | "excess" -> subex := (ke, le) :: !subex
             | _ -> submiss := (ke, le) :: !submiss)
          | None -> ())
        injected;
      pairs
    in
    let entry_binds =
      List.concat
        (List.map
           (fun (kf, pf) ->
             match kf, pf with
             | Atom (_, Keyword "req!"), Vector (_, items) ->
               (* {:req! [[pat key] ...]} — entry-level required bindings *)
               List.concat
                 (List.map
                    (fun it ->
                      match it with
                      | Vector (vl, [| pf'; kf' |]) ->
                        let kty, ke, disp, getf =
                          match kf' with
                          | Atom (sl, Keyword k) -> TKeyword, mk sl TKeyword (EKeyword k), ":" ^ k, kw_get k
                          | Atom (sl, Str k) -> TString, mk sl TString (EStr k), "\"" ^ k ^ "\"", str_get k
                          | Atom (sl, Symbol k) -> TSymbol, mk sl TSymbol (ESymbol k), "'" ^ k, sym_get k
                          | _ -> type_error (floc kf') ":req! keys must be keyword/string/symbol"
                        in
                        push1 vl pf' kty ke disp true getf
                      | _ -> type_error (floc it) ":req! entries must be [pattern key] vectors")
                    (Array.to_list items))
                          | Atom (_, Keyword d), Vector (_, items) ->
               let ns, base =
                 match String.rindex_opt d '/' with
                 | Some i -> Some (String.sub d 0 i), String.sub d (i + 1) (String.length d - i - 1)
                 | None -> None, d
               in
               (match base with
                | "keys" | "keys!" ->
                  keys_walk ns base (base = "keys!") TKeyword
                    (fun sl k -> mk sl TKeyword (EKeyword k)) (fun k -> ":" ^ k)
                    (fun kn def -> kw_get kn def) items
                | "strs" | "strs!" ->
                  keys_walk ns base (base = "strs!") TString
                    (fun sl k -> mk sl TString (EStr k)) (fun k -> "\"" ^ k ^ "\"")
                    (fun kn def -> str_get kn def) items
                | "syms" | "syms!" ->
                  keys_walk ns base (base = "syms!") TSymbol
                    (fun sl k -> mk sl TSymbol (ESymbol k)) (fun k -> "'" ^ k)
                    (fun kn def -> sym_get kn def) items
                | _ -> entry kf pf)
| Atom (_, Symbol "&"), Vector (_, syms) ->
               incr map_amp;
               if !map_amp > 1 then type_error (floc kf) "& can only appear once";
               (* map-level & doc-only keys: not bound; static misses are
                  E101, opaque maps get a runtime contains?-or-throw *)
               List.concat
                 (List.map
                    (fun sf ->
                      match sf with
                      | Atom (sl, Symbol sn) ->
                        let vt = fresh_var () in
                        unify ml rhs.ety (TMap (TKeyword, vt));
                        (match keyset with
                         | Some _ -> miss_check sl (":" ^ sn); []
                         | None ->
                           let ke = mk sl TKeyword (EKeyword sn) in
                           sel_keys := ke :: !sel_keys;
                           let has =
                             mk ml TBool
                               (ECall
                                  ( mk ml (TFun ([ TMap (TKeyword, vt); TKeyword ], TBool)) (EBuiltin "contains?")
                                  , [ tmp_e; ke ] ))
                           in
                           let thr =
                             mk ml TUnit
                               (ECall
                                  ( mk ml (TFun ([ TCon ("exn", []) ], TUnit)) (EBuiltin "throw")
                                  , [ mk ml (TCon ("exn", []))
                                        (ECall
                                           ( mk ml (TFun ([ TString ], TCon ("exn", []))) (EBuiltin "exn")
                                           , [ mk ml TString (EStr ("missing key :" ^ sn)) ] )) ] ))
                           in
                           let cb = fresh_binder "_dc" in
                           cb.bty <- TUnit;
                           [ (cb, mk ml TUnit (EIf (has, mk ml TUnit ENil, thr))) ])
                      | _ -> type_error (floc sf) "& entries must be symbols")
                    (Array.to_list syms))
             | Atom (_, Symbol "&"), _ -> type_error (floc kf) "'&' expects a vector of key names ({... & [k]})"
             | Atom (_, Keyword ("select" | "all" | "excess" | "missing")), _ -> []
             | Atom (_, Keyword "as"), Atom (sl, Symbol sn) ->
               bind_pattern ctx sl (Atom (sl, Symbol sn)) (mk ml rhs.ety (ELocal tmp))
             | Atom (_, Keyword "or"), Map _ -> []
             | _ -> entry kf pf)
           kvs)
    in
    (* dm: :or defaults keyed by their looked-up key expr *)
    let dm_pairs =
      List.filter_map
        (fun (dk, de, b) ->
          match dk with
          | Atom (_, Symbol s) ->
            (match Hashtbl.find_opt b2k (local_name s) with
             | Some ke -> Some (ke, mk ml de.ety (ELocal b))
             | None ->
               if select_sym <> None || all_sym <> None then
                 type_error (floc dk)
                   (Printf.sprintf "symbol %s in :or does not refer to a binding" s);
               Some (mk ml TSymbol (ESymbol s), mk ml de.ety (ELocal b)))
          | Atom (sl, Keyword k) -> Some (mk sl TKeyword (EKeyword k), mk ml de.ety (ELocal b))
          | Atom (sl, Str s) -> Some (mk sl TString (EStr s), mk ml de.ety (ELocal b))
          | _ -> None)
        gdefs
    in
    let dm = mk ml (TMap (fresh_var (), fresh_var ())) (EMapLit dm_pairs) in
    let subs_map lst =
      mk ml (TMap (fresh_var (), fresh_var ())) (EMapLit lst)
    in
    let sel_vec = mk ml (TVec TAny) (EVecLit (List.rev !sel_keys)) in
    let tail_binds =
      List.concat
        [ (match select_sym with
           | Some sn ->
             let merged = merge2 (merge2 dm tmp_e) (subs_map !subsel) in
             let kt = fresh_var () and vt = fresh_var () in
             unify ml merged.ety (TMap (kt, vt));
             let se =
               mk ml (TMap (kt, vt))
                 (ECall
                    ( mk ml (TFun ([ TMap (kt, vt); TVec TAny ], TMap (kt, vt))) (EBuiltin "select-keys")
                    , [ merged; sel_vec ] ))
             in
             bind_pattern ctx ml (Atom (ml, Symbol sn)) se
           | None -> [])
        ; (match all_sym with
           | Some sn ->
             bind_pattern ctx ml (Atom (ml, Symbol sn)) (merge2 (merge2 dm tmp_e) (subs_map !suba))
           | None -> [])
        ; (match excess_sym with
           | Some sn ->
             let kt = fresh_var () and vt = fresh_var () in
             unify ml tmp_e.ety (TMap (kt, vt));
             let dis =
               mk ml (TMap (kt, vt))
                 (ECall
                    ( mk ml (TFun ([ TMap (kt, vt); TVec TAny ], TMap (kt, vt))) (EBuiltin "dissoc-in")
                    , [ tmp_e; sel_vec ] ))
             in
             let merged = if !subex = [] then dis else merge2 dis (subs_map !subex) in
             bind_pattern ctx ml (Atom (ml, Symbol sn)) merged
           | None -> [])
        ; (match missing_sym with
           | Some sn ->
             let cur =
               match !miss_cur with
               | Some b -> mk ml (TMap (mkt, TUnit)) (ELocal b)
               | None -> mk ml (TMap (mkt, TUnit)) (EMapLit [])
             in
             (* flat merge: every sub-pattern's missing map folds into the
                outer one, so all collected keys stay `key -> ()` markers *)
             let merged =
               List.fold_left merge2 cur (List.map snd !submiss)
             in
             bind_pattern ctx ml (Atom (ml, Symbol sn)) merged
           | None -> [])
        ]
    in
    List.concat
      [ List.map (fun (_, de, b) -> (b, de)) gdefs
      ; [ (tmp, rhs) ]
      ; entry_binds
      ; tail_binds
      ]
  | _ -> type_error l "unsupported destructuring pattern"

and infer_let ctx l binds body =
  let items = Array.to_list binds in
  let saved = ctx.env and saved_imp = ctx.implicits in
  let rec go acc = function
    | [] -> List.rev acc
    | bform :: eform :: rest ->
      let e = infer_expr ctx eform in
      let pairs = bind_pattern ctx l bform e in
      go (List.rev_append pairs acc) rest
    | _ -> type_error l "let requires an even number of binding forms"
  in
  let pairs = go [] items in
  let body_es = List.map (infer_expr ctx) body in
  ctx.env <- saved; ctx.implicits <- saved_imp;
  let body_e = match body_es with [] -> mk l TUnit ENil | [ e ] -> e | es -> mk l (last es).ety (EDo es) in
  mk l body_e.ety (ELet (pairs, body_e))

and infer_and ctx l args =
  match args with
  | [] -> mk l TBool (EBool true)
  | [ a ] -> infer_expr ctx a  (* last position: the value flows out *)
  | a :: rest ->
    let e = infer_expr ctx a in
    (* mid args: bool unifies; `any` uses dyn truthiness at emit; any
       other concrete type is statically truthy *)
    (match repr e.ety with TAny -> () | TVar _ -> unify e.loc e.ety TBool
     | _ -> ());
    let r = infer_and ctx l rest in
    (* (and a b … last): when `last` is bool the whole form is bool; when
       it is `any` or any other concrete type the result is `value|false`
       — a union lg carries as dyn, so both branches box *)
    let rt = match repr r.ety with TBool -> TBool | _ -> TAny in
    let r' = if rt = TAny && repr r.ety <> TAny then mk l TAny (EBox r) else r in
    let eelse =
      if rt = TAny then mk l TAny (EBox (mk l TBool (EBool false)))
      else mk l TBool (EBool false)
    in
    mk l rt (EIf (e, r', eelse))

and infer_or ctx l args =
  match args with
  | [] -> mk l TBool (EBool false)
  | [ a ] -> infer_expr ctx a
  | a :: rest ->
    let e = infer_expr ctx a in
    (match repr e.ety with TAny -> () | TVar _ -> unify e.loc e.ety TBool
     | _ -> ());
    let r = infer_or ctx l rest in
    (* (or a b … last): bool last -> bool; anything else -> dyn
       (value|true union). For `or` the literal is `true` *)
    let rt = match repr r.ety with TBool -> TBool | _ -> TAny in
    let r' = if rt = TAny && repr r.ety <> TAny then mk l TAny (EBox r) else r in
    let ethen =
      if rt = TAny then mk l TAny (EBox (mk l TBool (EBool true)))
      else mk l TBool (EBool true)
    in
    mk l rt (EIf (e, ethen, r'))

and final_ret t =
  match repr t with TFun (_, r) -> final_ret r | _ -> t

(* `(try body… (catch e h…) (finally f…))` — body joins the catch
   handler type via the same branch rules as `if` (option-widening
   included); finally is inferred for effects and its value dropped.
   Emits `try..with` wrapped in `Fun.protect` for finally (OCaml has
   no `finally` keyword; Fun.protect covers success and exception). *)
and infer_try ctx l forms =
  let is_clause = function
    | List (_, Atom (_, Symbol ("catch" | "finally")) :: _) -> true
    | _ -> false
  in
  let rec take_body acc = function
    | f :: rest when not (is_clause f) -> take_body (f :: acc) rest
    | rest -> (List.rev acc, rest)
  in
  let body_fs, clauses = take_body [] forms in
  if body_fs = [] then type_error l "try requires a body";
  let body_e =
    match List.map (infer_expr ctx) body_fs with
    | [ e ] -> e
    | es -> mk l (last es).ety (EDo es)
  in
  (* known OCaml exception payloads bind precisely; everything else is
     an opaque `any` value on the handler side *)
  let exn_payload_ty = function
    | "Failure" | "Invalid_argument" | "Sys_error" -> TString
    | _ -> TAny
  in
  let parse_clause catch finally = function
    | List (cl, Atom (_, Symbol "catch") :: pat :: hs) ->
      if catch <> None then type_error cl "try takes a single catch clause";
      if hs = [] then type_error cl "catch requires a handler body";
      let saved = ctx.env in
      let finish =
        match pat with
        | Atom (_, Symbol s) ->
          let b = fresh_binder s in
          b.bty <- TCon ("exn", []);
          ctx.env <- (s, { vscheme = mono b.bty; vkind = KLocal b; vvariadic = false }) :: ctx.env;
          fun he -> CatchAll (b, he)
        | List (_, Atom (_, Symbol ctor) :: pargs) ->
          if String.length ctor = 0 || ctor.[0] <> Char.uppercase_ascii ctor.[0] then
            type_error cl "catch pattern must be an OCaml exception constructor (capitalized)";
          let binders =
            List.map
              (fun a ->
                match a with
                | Atom (_, Symbol s) ->
                  let b = fresh_binder s in
                  let t = exn_payload_ty ctor in
                  b.bty <- t;
                  if s <> "_" then
                    ctx.env <- (s, { vscheme = mono t; vkind = KLocal b; vvariadic = false }) :: ctx.env;
                  b
                | _ -> type_error cl "catch pattern args must be symbols or _")
              pargs
          in
          fun he -> CatchPat (ctor, binders, he)
        | _ -> type_error cl "catch binds a symbol or a constructor pattern"
      in
      let hes = List.map (infer_expr ctx) hs in
      ctx.env <- saved;
      let he = (match hes with [ e ] -> e | es -> mk cl (last es).ety (EDo es)) in
      (Some (finish he), finally)
    | List (cl, Atom (_, Symbol "finally") :: fs) ->
      if finally <> None then type_error cl "try takes a single finally clause";
      if fs = [] then type_error cl "finally requires a body";
      let fes = List.map (infer_expr ctx) fs in
      let fe = (match fes with [ e ] -> e | es -> mk cl (last es).ety (EDo es)) in
      (catch, Some fe)
    | List (cl, _) -> type_error cl "try clauses must be (catch e body…) | (catch (Ctor a…) body…) | (finally body…)"
    | _ -> type_error l "try clauses must be (catch e body…) | (catch (Ctor a…) body…) | (finally body…)"
  in
  let catch, finally = List.fold_left (fun (c, f) cl -> parse_clause c f cl) (None, None) clauses in
  let ret, body_e, catch =
    match catch with
    | Some c ->
      let h = (match c with CatchAll (_, h) -> h | CatchPat (_, _, h) -> h) in
      let r, b2, h2 = join_branches ctx l body_e h in
      let c2 =
        (match c with
         | CatchAll (b, _) -> CatchAll (b, h2)
         | CatchPat (t, bs, _) -> CatchPat (t, bs, h2))
      in
      (r, b2, Some c2)
    | None -> (body_e.ety, body_e, None)
  in
  mk l ret (ETry (body_e, catch, finally))

and infer_cond ctx l args =
  match args with
  | [] -> mk l TUnit ENil
  | [ _ ] -> type_error l "cond requires pairs"
  | Atom (_, Keyword "else") :: e :: _ -> infer_expr ctx e
  | c :: e :: rest -> infer_if ctx l c e (List (l, Atom (l, Symbol "cond") :: rest))

and infer_if_let ctx l b src body =
  let src_e = infer_expr ctx src in
  let payload = fresh_var () in
  unify src_e.loc src_e.ety (TOption payload);
  let _, _, inner = split_meta ctx b in
  let name = match inner with Atom (_, Symbol s) -> s | _ -> type_error l "if-let binding must be a symbol" in
  let binder = fresh_binder name in
  binder.bty <- payload;
  let saved = ctx.env and saved_imp = ctx.implicits in
  ctx.env <- (name, { vscheme = mono payload; vkind = KLocal binder; vvariadic = false }) :: ctx.env;
  let then_f, else_f =
    match body with [ t ] -> (t, Atom (l, Nil)) | [ t; e ] -> (t, e) | _ -> type_error l "if-let takes then/else"
  in
  let te = infer_expr ctx then_f in
  ctx.env <- saved; ctx.implicits <- saved_imp;
  let ee = infer_expr ctx else_f in
  let ret, te, ee = join_branches ctx l te ee in
  mk l ret (EMatchOpt (src_e, binder, te, ee))

(* match lowers to a nested if/let chain over existing forms — no new edesc.
   Clause forms:
     literal atom          -> guard `=` then body
     _ or symbol           -> (bind &) body   (irrefutable)
     [p1 .. pn]            -> guard count=n, then per-elem destructure
     {map pattern}         -> irrefutable destructure *)
and infer_match ctx l scrut clauses =
  let se = infer_expr ctx scrut in
  (* Lowering can inspect the scrutinee in several arms, or none for a
     wildcard. Bind computations once even when no arm reads the result.
     Lean reconstructs a single pure match from the shared expression. *)
  let sref, wrap =
    match se.desc with
    | ELocal _ | EGlobal _ -> (fun () -> se), Fun.id
    | _ when !(Ocaml_sig.backend) = "lean" -> (fun () -> se), Fun.id
    | _ ->
      let b = fresh_binder "scrut" in
      b.bty <- se.ety;
      b.blit <- is_lit se;
      let local = mk se.loc se.ety (ELocal b) in
      (fun () -> b.bused <- b.bused + 1; local),
      (fun body -> mk l body.ety (ELet ([ (b, se) ], body)))
  in
  if List.length clauses mod 2 <> 0 then type_error l "match requires pattern/body pairs";
  let ret = fresh_var () in
  let lit_expr = function
    | Atom (al, a) ->
      (match a with
       | Int i -> Some (mk al TInt (EInt i))
       | Float x -> Some (mk al TFloat (EFloat x))
       | Bool b -> Some (mk al TBool (EBool b))
       | Char c -> Some (mk al TChar (EChar c))
       | Str s2 -> Some (mk al TString (EStr s2))
       | Keyword k -> Some (mk al TKeyword (EKeyword k))
       | Nil -> Some (mk al TAny ENil)
       | _ -> None)
    | _ -> None
  in
  let scrut_any = match repr se.ety with TAny -> true | _ -> false in
  let eq_guard subject le =
    unify le.loc subject.ety le.ety;
    let op = match repr subject.ety with TAny -> "dyn-eq" | _ -> "=" in
    let ce = mk l (TFun ([ subject.ety; subject.ety ], TBool)) (EBuiltin op) in
    mk l TBool (ECall (ce, [ subject; le ]))
  in
  let simple = function
    | Atom (_, Symbol ("None" | "Some")) -> false
    | Atom (pl, Symbol name) ->
      (match find_variant ctx pl name with Some v -> v.vc_nfields > 0 | None -> true)
    | _ -> false
  in
  (* A nested test always receives the next outer arm as its failure
     continuation. Bind field variables directly in the constructor match. *)
  let rec compile subject pat =
    let pl = atom_loc pat in
    let variant ctor fields types result =
      unify pl subject.ety result;
      if List.length fields <> List.length types then type_error pl (ctor ^ ": pattern arity mismatch");
      let bs, tests = List.split (List.map2 field fields types) in
      fun yes no ->
        let success = List.fold_right (fun test body -> test body no) tests yes in
        mk pl ret (EVariant (subject, ctor, bs, success, no))
    in
    let list_element () =
      match repr subject.ety with
      | TList t -> t
      | TVar _ -> fresh_var ()
      | _ -> type_error pl "list pattern requires a list"
    in
    let option p =
      let t = if repr subject.ety = TAny then TAny else fresh_var () in
      unify pl subject.ety (TOption t);
      let b, test = field p t in
      fun yes no -> mk pl ret (EMatchOpt (subject, b, test yes no, no))
    in
    match pat with
    | Atom (_, Symbol "None") ->
      let some = option (Atom (pl, Symbol "_")) in
      fun yes no -> some no yes
    | List (_, [Atom (_, Symbol "Some"); p]) -> option p
    | Quote (_, List (_, [])) | List (_, [Atom (_, Symbol "quote"); List (_, [])]) ->
      variant "[]" [] [] (TList (list_element ()))
    | List (_, [Atom (_, Symbol "cons"); hd; tl]) ->
      let a = list_element () in
      variant "(::)" [hd; tl] [a; TList a] (TList a)
    | Atom (_, Symbol c) | List (_, Atom (_, Symbol c) :: _) ->
      let fields = match pat with List (_, _ :: ps) -> ps | _ -> [] in
      (match find_variant ctx pl c with
       | None -> type_error pl ("unknown pattern constructor " ^ c)
       | Some vc ->
         let types, result = match repr (instantiate vc.vc_scheme) with
           | TFun (ts, r) -> ts, r | t -> [], t in
         variant vc.vc_ocaml fields types result)
    | _ ->
      (match lit_expr pat with
       | Some le ->
         let guard = eq_guard subject le in
         fun yes no -> mk pl ret (EIf (guard, yes, no))
       | None -> type_error pl "unsupported nested pattern")
  and field p t =
    if simple p then (
      let name = Option.get (symbol_name p) in
      let b = fresh_binder name in
      b.bty <- t;
      if name <> "_" then
        ctx.env <- (name, {vscheme = mono t; vkind = KLocal b; vvariadic = false}) :: ctx.env;
      b, (fun yes _ -> yes))
    else
      let b = fresh_binder "field" in
      b.bty <- t;
      b.bused <- 1;
      b, compile (mk (atom_loc p) t (ELocal b)) p
  in
  let constructor_clause pat body =
    let saved = ctx.env and saved_imp = ctx.implicits in
    let build = compile (sref ()) pat in
    let te = infer_expr ctx body in
    ctx.env <- saved; ctx.implicits <- saved_imp;
    (* Nested tests share a failure path. Bind it once to avoid copying
       all subsequent arms into each failure branch of the typed tree. *)
    match pat with
    | List (_, _ :: fields) when not (List.for_all simple fields) ->
      te, (fun yes no ->
        let k = fresh_binder "fallthrough" in
        k.bty <- TFun ([], ret);
        k.bused <- 2;
        let fallback = mk l k.bty (EFun {fname = None; fself = None; params = [];
          variadic = None; body = no; fescapes = false}) in
        let invoke = mk l ret (ECall (mk l k.bty (ELocal k), [])) in
        mk l ret (ELet ([(k, fallback)], build yes invoke)))
    | _ -> te, build
  in
  let seen = Hashtbl.create 8 in
  (* ctor name for exhaustiveness bookkeeping, ignoring an ns/ qualifier *)
  let ctor_key c =
    match String.index_opt c '/' with
    | Some i -> String.sub c (i + 1) (String.length c - i - 1)
    | None -> c
  in
  let note pat =
    match pat with
    | Atom (_, Symbol "_") -> Hashtbl.replace seen "_" ()
    | Atom (_, Symbol "None") -> Hashtbl.replace seen "None" ()
    | Atom (_, Symbol "Some") -> Hashtbl.replace seen "Some" ()
    | Atom (_, Symbol c) when find_variant ctx (atom_loc pat) c <> None -> Hashtbl.replace seen (ctor_key c) ()
    | Atom (_, Symbol _) -> Hashtbl.replace seen "*" ()
    | Atom (_, Bool bv) -> Hashtbl.replace seen (string_of_bool bv) ()
    | Atom _ -> Hashtbl.replace seen "lit" ()
    | List (_, [Atom (_, Symbol "Some"); p]) when simple p -> Hashtbl.replace seen "Some" ()
    | List (_, Atom (_, Symbol c) :: ps) when List.for_all simple ps && find_variant ctx (atom_loc pat) c <> None -> Hashtbl.replace seen (ctor_key c) ()
    | _ -> Hashtbl.replace seen "lit" ()
  in
  let rec analyze = function
    | [] -> []
    | pat :: body_f :: rest ->
      note pat;
      let clause =
        (match lit_expr pat with
         | Some le ->
           let saved = ctx.env and saved_imp = ctx.implicits in
           let te = infer_expr ctx body_f in
           ctx.env <- saved; ctx.implicits <- saved_imp;
           (te, fun te' next -> mk l ret (EIf (eq_guard (sref ()) le, te', next)))
         | None ->
           (match pat with
            | Atom (_, Symbol "None") ->
              let dead = fresh_binder "_" in
              dead.bty <- (if scrut_any then TAny else fresh_var ());
              unify l se.ety (TOption dead.bty);
              let saved = ctx.env and saved_imp = ctx.implicits in
              let te = infer_expr ctx body_f in
              ctx.env <- saved; ctx.implicits <- saved_imp;
              (te, fun te' next -> mk l ret (EMatchOpt (sref (), dead, next, te')))
            | Atom (_, Symbol "_") ->
              let te = infer_expr ctx body_f in
              (te, fun te' _ -> te')
            | Atom (_, Symbol c)
                when (match find_variant ctx (atom_loc pat) c with
                      | Some v -> v.vc_nfields = 0 | None -> false) ->
              let vc = Option.get (find_variant ctx (atom_loc pat) c) in
              let it = instantiate vc.vc_scheme in
              unify (atom_loc pat) se.ety it;
              let saved = ctx.env and saved_imp = ctx.implicits in
              let te = infer_expr ctx body_f in
              ctx.env <- saved; ctx.implicits <- saved_imp;
              (te, fun te' next -> mk l ret (EVariant (sref (), vc.vc_ocaml, [], te', next)))
            | Atom (_, Symbol _) ->
              let saved = ctx.env and saved_imp = ctx.implicits in
              let pairs = bind_pattern ctx (atom_loc pat) pat (sref ()) in
              let te = infer_expr ctx body_f in
              ctx.env <- saved; ctx.implicits <- saved_imp;
              (te, fun te' _ -> mk l ret (ELet (pairs, te')))
            | Quote (_, List (_, [])) | List (_, [Atom (_, Symbol "quote"); List (_, [])])
            | List (_, Atom (_, Symbol "cons") :: _) -> constructor_clause pat body_f
            | List (_, Atom (_, Symbol c) :: _) when find_variant ctx (atom_loc pat) c <> None ->
              constructor_clause pat body_f
            | List (_, [Atom (_, Symbol "Some"); (Atom _ | List _ | Quote _ as p)])
                when not (simple p) ->
              constructor_clause pat body_f
            | Map (ml, _) ->
              if scrut_any then (
                let dm = fresh_binder "mm" in
                dm.bty <- TMap (TAny, TAny);
                let saved = ctx.env and saved_imp = ctx.implicits in
                let pairs = bind_pattern ctx ml pat (mk ml (TMap (TAny, TAny)) (ELocal dm)) in
                let te = infer_expr ctx body_f in
                ctx.env <- saved; ctx.implicits <- saved_imp;
                (te, fun te' next -> mk l ret (EDynMap (sref (), dm, mk l ret (ELet (pairs, te')), next))))
              else (
                let saved = ctx.env and saved_imp = ctx.implicits in
                let pairs = bind_pattern ~key_source:se ctx ml pat (sref ()) in
                let te = infer_expr ctx body_f in
                ctx.env <- saved; ctx.implicits <- saved_imp;
                (te, fun te' _ -> mk l ret (ELet (pairs, te'))))
            | Vector (vl, items) ->
              let n = Array.length items in
              if scrut_any then (
                let dv = fresh_binder "mv" in
                dv.bty <- TVec TAny;
                let dv_e = mk vl (TVec TAny) (ELocal dv) in
                let pairs = bind_pattern ctx vl pat dv_e in
                let cnt = mk vl TInt (ECall (mk vl (TFun ([ TVec TAny ], TInt)) (EBuiltin "count"), [ dv_e ])) in
                let guard = mk vl TBool (ECall (mk vl (TFun ([ TInt; TInt ], TBool)) (EBuiltin "="), [ cnt; mk vl TInt (EInt n) ])) in
                let saved = ctx.env and saved_imp = ctx.implicits in
                let te = infer_expr ctx body_f in
                ctx.env <- saved; ctx.implicits <- saved_imp;
                (te, fun te' next -> mk l ret (EDynVec (sref (), dv, mk l ret (EIf (guard, mk l ret (ELet (pairs, te')), next)), next))))
              else (
                let el = fresh_var () in
                unify vl se.ety (TVec el);
                let cnt = mk vl TInt (ECall (mk vl (TFun ([ TVec el ], TInt)) (EBuiltin "count"), [ sref () ])) in
                let guard = mk vl TBool (ECall (mk vl (TFun ([ TInt; TInt ], TBool)) (EBuiltin "="), [ cnt; mk vl TInt (EInt n) ])) in
                let saved = ctx.env and saved_imp = ctx.implicits in
                let pairs = bind_pattern ctx vl pat (sref ()) in
                let te = infer_expr ctx body_f in
                ctx.env <- saved; ctx.implicits <- saved_imp;
                (te, fun te' next -> mk l ret (EIf (guard, mk l ret (ELet (pairs, te')), next))))
            | List (_, Atom (_, Symbol "Some") :: [ p ]) ->
              let pl = atom_loc p in
              let nb = fresh_binder "ov" in
              nb.bty <- (if scrut_any then TAny else fresh_var ());
              unify pl se.ety (TOption nb.bty);
              let saved = ctx.env and saved_imp = ctx.implicits in
              let pairs = bind_pattern ctx pl p (mk pl nb.bty (ELocal nb)) in
              let te = infer_expr ctx body_f in
              ctx.env <- saved; ctx.implicits <- saved_imp;
              (te, fun te' next -> mk l ret (EMatchOpt (sref (), nb, mk l ret (ELet (pairs, te')), next)))
            | List (_, Atom (_, Symbol "quote") :: [ qf ]) ->
              (match lit_expr qf with
               | Some le ->
                 let saved = ctx.env and saved_imp = ctx.implicits in
                 let te = infer_expr ctx body_f in
                 ctx.env <- saved; ctx.implicits <- saved_imp;
                 (te, fun te' next -> mk l ret (EIf (eq_guard (sref ()) le, te', next)))
               | None -> type_error l "unsupported quoted match pattern")
            | _ -> type_error l "unsupported match pattern"))
      in
      clause :: analyze rest
    | _ -> type_error l "match requires pattern/body pairs"
  in
  let items = analyze clauses in
  if not (Hashtbl.mem seen "_" || Hashtbl.mem seen "*") then
    (match repr se.ety with
     | TCon (vn, _) when Hashtbl.mem ctx.vtypes vn ->
       let missing = List.filter (fun c -> not (Hashtbl.mem seen c)) (Hashtbl.find ctx.vtypes vn) in
       if missing <> [] then
         Err.warn l "W401"
           (Printf.sprintf "non-exhaustive match on `%s`: missing %s" vn (String.concat ", " missing))
     | TOption _ ->
       if not (Hashtbl.mem seen "None" && Hashtbl.mem seen "Some") then
         Err.warn l "W402" "non-exhaustive match on option: cover both Some and None (or add a catch-all)"
     | TBool ->
       if not (Hashtbl.mem seen "true" && Hashtbl.mem seen "false") then
         Err.warn l "W402" "non-exhaustive match on bool: cover both true and false"
     | _ -> ());
  let ret_any =
    List.exists (fun (te, _) -> match repr te.ety with TAny -> true | _ -> false) items
  in
  if ret_any then
    (match repr ret with TVar v -> v.link <- Some TAny | _ -> ());
  if not ret_any && List.exists (fun (te, _) ->
    match te.desc with EVecLit [] | EListLit [] -> true | _ -> false) items then
    List.iter (fun (te, _) -> match repr te.ety with
      | TSeq _ -> unify te.loc ret te.ety
      | _ -> ()) items;
  (* unify every arm into ret even when it resolved to `any`: arms whose
     type is still an open var (e.g. a recursive call's return) must settle
     on `any` too — otherwise emit-time conv sees an unresolved var while
     the arm's OCaml value is dyn, and the arms no longer share a type *)
  List.iter (fun (te, _) -> unify te.loc ret te.ety) items;
  let join te =
    if ret_any && not (match repr te.ety with TAny -> true | _ -> false)
    then mk te.loc TAny (EBox te) else te
  in
  let body =
    List.fold_right
      (fun (te, build) next -> build (join te) next)
      items
      (mk l ret (ECall (mk l (TFun ([ TUnit ], ret)) (EBuiltin "no-match"), [ mk l TUnit ENil ])))
  in
  wrap body

and infer_fn_call ctx l rest =
  match rest with
  | Vector (_, params) :: body -> infer_fn ctx l None params body
  | Atom (_, Symbol name) :: Vector (_, params) :: body -> infer_fn ctx l (Some name) params body
  | _ -> type_error l "malformed fn"

and macro_lookup ctx s =
  let s' = Macro.unmark s in
  match String.index_opt s' '/' with
  | Some i ->
    let ns = String.sub s' 0 i and n = String.sub s' (i + 1) (String.length s' - i - 1) in
    let target = match List.assoc_opt ns ctx.modl.requires with Some f -> f | None -> ns in
    Macro.find_macro target n
  | None ->
    (* bare macro names resolve only within a module boundary: a marked
       (template-introduced) name looks in its macro's module first, an
       unmarked one only in the current module — no shared fallback *)
    (match Macro.mark_origin s with
     | Some mns ->
       (match Macro.find_macro mns s' with
        | Some _ as r -> r
        | None -> Macro.find_macro ctx.modl.mname s')
     | None -> Macro.find_macro ctx.modl.mname s')

(* clone a type with fresh unification vars — used to match an implicit
   entry against a needed dictionary type without mutating the entry *)
and shallow_clone t =
  let tbl = Hashtbl.create 7 in
  let rec go t =
    match repr t with
    | TVar v ->
      (match Hashtbl.find_opt tbl v.id with
       | Some x -> x
       | None -> let x = fresh_var () in Hashtbl.replace tbl v.id x; x)
    | TImplicit t -> TImplicit (go t)
    | TList t -> TList (go t)
    | TVec t -> TVec (go t)
    | TSet t -> TSet (go t)
    | TAtom t -> TAtom (go t)
    | TOption t -> TOption (go t)
    | TMap (k, v) -> TMap (go k, go v)
    | TTuple ts -> TTuple (List.map go ts)
    | TCon (n, ts) -> TCon (n, List.map go ts)
    | TFun (ts, r) -> TFun (List.map go ts, go r)
    | t -> t
  in
  ignore tbl; go t

and implicit_resolve ctx l (needed : ty) : expr =
  let rec go = function
    | [] -> type_error l ("no implicit instance of type " ^ string_of_ty needed ^ " in scope")
    | (ety, thunk) :: rest ->
      let cand = shallow_clone ety in
      (match (try unify l cand needed; true with Type_error _ | Err.E _ -> false) with
       | true -> thunk ()
       | false -> go rest)
  in
  go ctx.implicits

(* append resolved implicit dictionaries when the callee's trailing
   params are TImplicit and the call supplies only the explicit prefix *)
and fill_implicits ctx l (ce : expr) (arg_es : expr list) : expr list =
  match repr ce.ety with
  | TFun (ts, _) ->
    let nexplicit, implicits = Typ.split_implicit_params ts in
    if implicits <> [] && List.length arg_es = nexplicit then begin
      (* pin shared type vars with the explicit arg types first —
         otherwise resolution order, not the argument type, picks the
         dict (e.g. a later string->string instance would steal an
         int call by unifying `a` to string) *)
      let explicit_ts = List.filteri (fun i _ -> i < nexplicit) ts in
      List.iter2 (fun st ae -> unify l st ae.ety) explicit_ts arg_es;
      arg_es @ List.map (fun t -> implicit_resolve ctx l (dimp t)) implicits
    end
    else arg_es
  | _ -> arg_es

and infer_app ctx l callee args =
  match callee with
  | Atom (_, Symbol s) ->
    (match macro_lookup ctx s with
     | Some fn ->
       let expanded =
         (try Macro.expand fn args l
          with Macro.Macro_error (l2, msg) -> type_error l2 msg)
       in
       infer_expr ctx expanded
     | None -> infer_app_no_macro ctx l s args)
  | Atom (_, Keyword k) ->
    let arg_es = List.map (infer_expr ctx) args in
    infer_special ctx l "kw-get" (mk l (fresh_var ()) (EBuiltin "kw-get"))
      (mk l TKeyword (EKeyword k) :: arg_es)
  | _ ->
    let ce = infer_expr ctx callee in
    let arg_es = List.map (infer_expr ctx) args in
    let arg_es = fill_implicits ctx l ce arg_es in
    let ret = fresh_var () in
    unify ce.loc ce.ety (TFun (List.map (fun e -> e.ety) arg_es, ret));
    mk l ret (ECall (ce, arg_es))

(* element type a collection argument contributes to a higher-order
   fn's parameter — deliberately does NOT commit a TVar to a coll *)
and coll_elem l name t =
  match repr t with
  | TVec a | TList a | TSeq a | TSet a -> a
  | TMap (k, v) -> TTuple [ k; v ]
  | TAny -> TAny
  | TVar _ -> fresh_var ()
  | TString -> TChar
  | _ -> type_error l (Printf.sprintf "%s: not a collection" name)

(* literal `(fn ...)` form -> expr, params pre-bound to `hints`.
   Pre-binding is what lets `(swap! v (fn [xs] (conj xs 2)))` see that
   `xs` is the atom's vec payload rather than defaulting `conj` to a
   list. Returns None for non-fn forms. *)
and is_fn_form = function
  | List (_, Atom (_, Symbol "fn") :: Vector (_, _) :: _) -> true
  | List (_, Atom (_, Symbol "fn") :: Atom (_, Symbol _) :: Vector (_, _) :: _) -> true
  | _ -> false

and infer_fn_form ?(hints = []) ctx l f : expr option =
  match f with
  | List (_, Atom (_, Symbol "fn") :: Vector (_, ps) :: body) ->
    Some (infer_fn ~hints ctx l None ps body)
  | List (_, Atom (_, Symbol "fn") :: Atom (_, Symbol n) :: Vector (_, ps) :: body) ->
    Some (infer_fn ~hints ctx l (Some n) ps body)
  | _ -> None

(* resolve `n` inside OCaml module `modpath` through its cmi signature.
   The emitted EGlobal carries the real compilation unit (Eio__Fiber), so
   the emitter writes Unit.name without knowing package structure. *)
and resolve_ocaml_value _ctx l s modpath n : expr =
  let open Ocaml_sig in
  let try_name nm =
    match lookup modpath nm with
    | Some r -> Some (nm, r)
    | None -> None
    | exception Unsupported t ->
      Err.err l "E102"
        (Printf.sprintf "ocaml.%s.%s: type not expressible in lg (%s)" modpath n t)
        []
  in
  let try_label nm =
    match lookup_label modpath nm with
    | Some r -> Some (nm, r)
    | None -> None
    | exception Unsupported t ->
      Err.err l "E102"
        (Printf.sprintf "ocaml.%s.%s: type not expressible in lg (%s)" modpath n t)
        []
  in
  (match
     match try_name (munge n) with
     | Some _ as r -> r
     | None ->
       (match try_name n with
        | Some _ as r -> r
        | None ->
          (match try_name (String.capitalize_ascii n) with
           | Some _ as r -> r
           | None -> try_name (String.capitalize_ascii (munge n))))
   with
   | Some (oname, (ps, ls, rt, is_ctor)) ->
     let unit =
       match Hashtbl.find_opt unit_paths modpath with
       | Some u -> u
       | None -> modpath
     in
     let ty = match ps with [] -> rt | _ -> TFun (ps, rt) in
     Hashtbl.replace ocaml_fns (unit ^ "." ^ oname) (ps, ls, rt, is_ctor);
     (match is_ctor with
      | true -> Hashtbl.replace ocaml_ctors (unit ^ "/" ^ oname) (List.length ps)
      | false -> ());
     mk l ty (EGlobal (unit, oname, s))
   | None ->
     (* record labels (`x/lbl r` -> `r.lbl`) are projections: they live
        in type declarations, not Sig_value — try them before failing *)
     (match
        match try_label (munge n) with
        | Some _ as r -> r
        | None ->
          (match try_label n with
           | Some _ as r -> r
           | None ->
             (match try_label (String.uncapitalize_ascii n) with
              | Some _ as r -> r
              | None -> try_label (String.uncapitalize_ascii (munge n))))
      with
      | Some (oname, (rty, fty)) ->
        let unit =
          match Hashtbl.find_opt unit_paths modpath with
          | Some u -> u
          | None -> modpath
        in
        Hashtbl.replace ocaml_gets (unit ^ "." ^ oname) (rty, fty);
        mk l (TFun ([ rty ], fty)) (EGlobal (unit, oname, s))
      | None ->
     (match signature_of modpath with
      | Some _ ->
        Err.err l "E102" (Printf.sprintf "ocaml.%s.%s: not found" modpath n) []
      | None ->
        Err.err l "E102"
          (Printf.sprintf
             "ocaml.%s: module not found — check the module path or require its package first ([ocaml.pkg/<name>])"
             modpath)
          [])))

(* `(m/f pos... :lbl v ...)` against an ocaml.* alias: positional args
   bind the signature's unlabelled params in order; keywords find their
   labelled/optional param (required labels must all be supplied, optional
   ones may be omitted — partial application over remaining positional
   params yields a plain TFun). Constructors go out as plain ECall. *)
and infer_ocaml_call ctx l s ce ps ls rt is_ctor args =
  let open Ocaml_sig in
  let signature = List.combine ps ls in
  let positional = List.filter_map (function t, ONo -> Some t | _ -> None) signature in
  let labels = List.filter_map (function
      | t, OLbl k -> Some (k, (t, false))
      | t, OOpt k -> Some (k, (t, true))
      | _, ONo -> None) signature in
  let seen_lbl = Hashtbl.create 5 in
  let argument t form =
    let e = infer_expr ctx form in
    (* Both LG arities compile to fun () -> ... at the host boundary. *)
    (match dimp t, dimp e.ety with
     | TFun ([TUnit], r), TFun ([], actual) -> unify e.loc r actual
     | _ -> unify e.loc t e.ety);
    e
  in
  (* Keep positional and labelled operands interleaved for normalization.
     OCaml resolves labels by name, so no signature-order sort is needed. *)
  let rec collect acc remaining = function
    | [Atom (kl, Keyword _)] -> type_error kl "label keyword needs a value"
    | Atom (kl, Keyword k) :: form :: rest ->
      if is_ctor then
        type_error l (Printf.sprintf "ocaml.%s: constructor fields are positional only" s);
      if Hashtbl.mem seen_lbl k then type_error kl ("duplicate label :" ^ k);
      Hashtbl.add seen_lbl k ();
      (match List.assoc_opt k labels with
       | None ->
         let available = List.map (fun (name, _) -> ":" ^ name) labels in
         type_error kl (Printf.sprintf "ocaml.%s: unknown label :%s%s" s k
           (if available = [] then "" else " — have " ^ String.concat ", " available))
       | Some (t, optional) ->
         let e = argument t form in
         let a = if optional then Ast.OOpt (k, t, e) else Ast.OLbl (k, t, e) in
         collect (a :: acc) remaining rest)
    | form :: rest ->
      (match remaining with
       | [] -> type_error l (Printf.sprintf "ocaml.%s: too many positional arguments (expects %d)"
                                s (List.length positional))
       | t :: more -> collect (Ast.OPos (t, argument t form) :: acc) more rest)
    | [] -> List.rev acc, remaining
  in
  let oargs, remaining = collect [] positional args in
  let oargs, remaining =
    match remaining with
    | t :: rest when not (List.exists (function Ast.OPos _ -> true | _ -> false) oargs) && repr t = TUnit ->
      oargs @ [Ast.OPos (t, mk l TUnit ENil)], rest
    | _ -> oargs, remaining
  in
  (* every required ~lbl must be supplied — a partial over an unsupplied
     labelled param is not expressible *)
  let missing =
    List.filter_map
      (fun (_, lb) ->
        match lb with
        | OLbl n -> if Hashtbl.mem seen_lbl n then None else Some (":" ^ n)
        | _ -> None)
      signature
  in
  (match missing with
   | [] -> ()
   | _ ->
     type_error l
       (Printf.sprintf "ocaml.%s: missing required labeled argument(s) %s"
          s (String.concat ", " missing)));
  (match is_ctor with
   | true ->
     if remaining <> [] then
       type_error l
         (Printf.sprintf "ocaml.%s: constructor takes %d field(s), got %d"
            s (List.length ps) (List.length oargs));
     mk l rt (ECall (ce, List.map oarg_expr oargs))
   | false ->
     let result_ty = match remaining with [] -> rt | _ -> TFun (remaining, rt) in
     mk l result_ty (EOCamlCall (ce, oargs)))

and infer_app_no_macro ctx l s args =
  (* multi-arity dispatch: (f x y) where `f` was defined with arity 2
     resolves to the `f__a2` global. *)
  let s =
    let candidate = s ^ "__a" ^ string_of_int (List.length args) in
    let target =
      match String.index_opt s '/' with
      | Some i ->
        let ns = String.sub s 0 i and n = String.sub s (i + 1) (String.length s - i - 1) in
        let tgt = match List.assoc_opt ns ctx.modl.requires with Some f -> f | None -> ns in
        (match Hashtbl.find_opt ctx.globals tgt with
         | Some tbl when Hashtbl.mem tbl (n ^ "__a" ^ string_of_int (List.length args)) ->
           Some (String.sub s 0 (i + 1) ^ n ^ "__a" ^ string_of_int (List.length args))
         | _ -> None)
      | None ->
        (match Hashtbl.find_opt ctx.globals ctx.modl.mname with
         | Some tbl when Hashtbl.mem tbl candidate -> Some candidate
         | _ -> None)
    in
    match target with Some s2 -> s2 | None -> s
  in
  let ce = infer_symbol ctx l s in
  (match ce.desc with
   | EGlobal (m, n, _) ->
     (match Hashtbl.find_opt ocaml_fns (m ^ "." ^ n) with
      | Some (ps, ls, rt, is_ctor) -> infer_ocaml_call ctx l s ce ps ls rt is_ctor args
      | None ->
        (match Hashtbl.find_opt ocaml_gets (m ^ "." ^ n), args with
         | Some (rty, fty), [ af ] ->
           let e = infer_expr ctx af in
           unify e.loc rty e.ety;
           mk l fty (EOcamlGet (e, n))
         | Some _, _ ->
           type_error l
             (Printf.sprintf
                "ocaml.%s.%s: a record label takes exactly the record value" m n)
         | None, _ -> infer_lg_call ctx l s ce args))
   | _ -> infer_lg_call ctx l s ce args)

and infer_core ctx l name hints =
  let params, body = List.assoc name core_functions in
  (* Library bindings must be insulated from caller locals, macros, aliases
     and globals, including user definitions of names like get and inc. *)
  let core = { ctx with env = []; globals = Hashtbl.create 1; implicits = [];
                        modl = { ctx.modl with mname = "lg.core"; requires = [] };
                        orefes = ref []; oaliases = ref []; multi_arity = Hashtbl.create 1 } in
  infer_fn ~hints core l None params body

and infer_lg_call ctx l s ce args =
  (* higher-order call convention: when the callee is an `(fn ...)`
     literal, infer the collection argument FIRST and pre-bind the fn's
     parameters to its element type — otherwise inference of the fn
     body commits before the call can tell it the element type *)
  let arg_es =
    match ce.desc, args with
    | EBuiltin ("map" | "mapv" | "filter" | "filterv" | "mapcat" | "every?" | "some"
               | "take-while" | "drop-while" | "sort-by" | "group-by" | "keep" | "filter-map"), [ fnf; cf ]
      when is_fn_form fnf ->
      let ce2 = infer_expr ctx cf in
      let et = coll_elem l "hof" ce2.ety in
      (match infer_fn_form ~hints:[ Some et ] ctx l fnf with
       | Some fe -> [ fe; ce2 ] | None -> assert false)
    | EBuiltin "map-indexed", [ fnf; cf ]
      when is_fn_form fnf ->
      let ce2 = infer_expr ctx cf in
      let et = coll_elem l "hof" ce2.ety in
      (match infer_fn_form ~hints:[ Some TInt; Some et ] ctx l fnf with
       | Some fe -> [ fe; ce2 ] | None -> assert false)
    | EBuiltin "reductions", [ fnf; zf; cf ]
      when is_fn_form fnf ->
      let ze = infer_expr ctx zf and ce2 = infer_expr ctx cf in
      let et = coll_elem l "reductions" ce2.ety in
      (match infer_fn_form ~hints:[ Some ze.ety; Some et ] ctx l fnf with
       | Some fe -> [ fe; ze; ce2 ] | None -> assert false)
    | EBuiltin "reduce", [ fnf; zf; cf ]
      when is_fn_form fnf ->
      let ze = infer_expr ctx zf and ce2 = infer_expr ctx cf in
      let et = coll_elem l "reduce" ce2.ety in
      (match infer_fn_form ~hints:[ Some ze.ety; Some et ] ctx l fnf with
       | Some fe -> [ fe; ze; ce2 ] | None -> assert false)
    | EBuiltin "swap!", [ af; fnf ]
      when is_fn_form fnf ->
      let ae = infer_expr ctx af in
      let at = fresh_var () in
      unify l ae.ety (TAtom at);
      (match infer_fn_form ~hints:[ Some at ] ctx l fnf with
       | Some fe -> [ ae; fe ] | None -> assert false)
    | EBuiltin "update", [ mf; kf; fnf ]
      when is_fn_form fnf ->
      let me = infer_expr ctx mf and ke = infer_expr ctx kf in
      let vt = fresh_var () in
      unify l me.ety (TMap (TKeyword, vt));
      (match infer_fn_form ~hints:[ Some vt ] ctx l fnf with
       | Some fe -> [ me; ke; fe ] | None -> assert false)
    | _ -> List.map (infer_expr ctx) args
  in
  (match ce.desc with
   | EBuiltin name when List.mem_assoc name core_functions
                        && (name <> "partial" || List.length arg_es = 2) ->
     let params, _ = List.assoc name core_functions in
     if List.length arg_es <> Array.length params then
       type_error l (Printf.sprintf "%s expects %d arguments" name (Array.length params));
     (match name, List.rev arg_es with
      | ("frequencies" | "group-by"), xs :: _ ->
        (match repr xs.ety with TMap _ -> type_error l (name ^ " on map") | _ -> ())
      | _ -> ());
     let fn = infer_core ctx l name (List.map (fun e -> Some e.ety) arg_es) in
     let result = match fn.ety with TFun (_, r) -> r | _ -> assert false in
     mk l result (ECall (fn, arg_es))
   | EBuiltin name when Primitive.mem name ->
     let signatures = Primitive.signatures name in
     mk l (Primitive.check l name signatures arg_es) (ECall (ce, arg_es))
   | EBuiltin name when is_numeric_op name -> infer_numeric l name arg_es
   | EBuiltin name when is_cmp_op name -> infer_cmp l name arg_es
   | EBuiltin name when is_special_builtin name -> infer_special ctx l name ce arg_es
   | _ ->
     (* variadic callsite rewrite: if callee is a global fn declared
        variadic (a & rest param), wrap extra args into a list literal *)
     let arg_es = rewrite_variadic_call ctx s l arg_es in
     let arg_es = fill_implicits ctx l ce arg_es in
     let ret = fresh_var () in
     unify ce.loc ce.ety (TFun (List.map (fun e -> e.ety) arg_es, ret));
     mk l ret (ECall (ce, arg_es)))

and rewrite_variadic_call ctx s l arg_es =
  match String.index_opt s '/' with
  | Some i when i > 0 ->
    let ns = String.sub s 0 i and n = String.sub s (i + 1) (String.length s - i - 1) in
    let target = match List.assoc_opt ns ctx.modl.requires with Some full -> full | None -> ns in
    (match Hashtbl.find_opt ctx.globals target with
     | Some tbl ->
       (match Hashtbl.find_opt tbl n with
        | Some { gsch = sch; gvar = true; gexp = true } ->
          (match repr sch.sty with
           | TFun (ts, _) when List.length ts >= 1 ->
             let fixed = List.length ts - 1 in
             if List.length arg_es > fixed then
               let hd, tl =
                 List.fold_left (fun (a, b) e -> if List.length a < fixed then (a @ [ e ], b) else (a, b @ [ e ])) ([], []) arg_es
               in
               hd @ [ mk l (List.nth ts (List.length ts - 1)) (EListLit tl) ]
             else if List.length arg_es = fixed then
               (* zero rest args: the rest list binds to () *)
               arg_es @ [ mk l (List.nth ts (List.length ts - 1)) (EListLit []) ]
             else arg_es
           | _ -> arg_es)
        | _ -> arg_es)
     | None -> arg_es)
  | _ ->
    (match Hashtbl.find_opt ctx.globals ctx.modl.mname with
     | Some tbl ->
       (match Hashtbl.find_opt tbl s with
        | Some { gsch = sch; gvar = true; gexp = true } ->
          (match repr sch.sty with
           | TFun (ts, _) ->
             let fixed = List.length ts - 1 in
             if List.length arg_es > fixed then
               let hd, tl =
                 List.fold_left (fun (a, b) e -> if List.length a < fixed then (a @ [ e ], b) else (a, b @ [ e ])) ([], []) arg_es
               in
               let elem = match repr (List.nth ts (List.length ts - 1)) with TList x -> x | t -> t in
               hd @ [ mk l (TList elem) (EListLit tl) ]
             else if List.length arg_es = fixed then
               (* zero rest args: the rest list binds to () *)
               let elem = match repr (List.nth ts (List.length ts - 1)) with TList x -> x | t -> t in
               arg_es @ [ mk l (TList elem) (EListLit []) ]
             else arg_es
           | _ -> arg_es)
        | _ -> arg_es)
     | None -> arg_es)

and infer_numeric l name arg_es =
  let float_op = String.length name > 0 && name.[String.length name - 1] = '.' in
  match arg_es with
  | [ a; b ] ->
    let nty =
      if float_op then TFloat
      else if match repr a.ety with TFloat -> true | _ -> (match repr b.ety with TFloat -> true | _ -> false)
      then TFloat else TInt
    in
    unify a.loc a.ety nty; unify b.loc b.ety nty;
    let op = if float_op then name else (match repr nty with TFloat -> name ^ "." | _ -> name) in
    mk l nty (ECall (mk l (TFun ([ nty; nty ], nty)) (EBuiltin op), arg_es))
  | [ a ] when name = "-" || name = "-." ->
    let nty = if float_op then TFloat else (match repr a.ety with TFloat -> TFloat | _ -> TInt) in
    unify a.loc a.ety nty;
    mk l nty (ECall (mk l (TFun ([ nty ], nty)) (EBuiltin (if nty = TFloat then "neg." else "neg")), arg_es))
  | a :: b :: rest ->
    (* variadic arithmetic: (+ a b c) = (+ (+ a b) c) *)
    List.fold_left (fun acc e -> infer_numeric l name [ acc; e ]) (infer_numeric l name [ a; b ]) rest
  | _ -> type_error l (name ^ " expects at least 1 numeric argument")

and infer_cmp l name arg_es =
  match arg_es with
  | [ a; b ] ->
    let nty = if match repr a.ety with TFloat -> true | _ -> (match repr b.ety with TFloat -> true | _ -> false) then TFloat else TInt in
    unify a.loc a.ety nty; unify b.loc b.ety nty;
    let op = match repr nty with TFloat -> name ^ "." | _ -> name in
    mk l TBool (ECall (mk l (TFun ([ nty; nty ], TBool)) (EBuiltin op), arg_es))
  | a1 :: (_ :: _ as rest) ->
    (* variadic comparison: (< a b c) = (and (< a b) (< b c)); each argument
       is bound once so effects are not repeated *)
    let temps =
      List.map
        (fun e ->
          let b = fresh_binder "c" in
          b.bty <- e.ety;
          (b, e))
        (a1 :: rest)
    in
    let locals = List.map (fun (b, e) -> mk l e.ety (ELocal b)) temps in
    let rec compare_pairs = function
      | x :: (y :: _ as rest) ->
        let cmp = infer_cmp l name [x; y] in
        if List.tl rest = [] then cmp
        else mk l TBool (EIf (cmp, compare_pairs rest, mk l TBool (EBool false)))
      | _ -> assert false
    in
    let chain = compare_pairs locals in
    mk l TBool (ELet (temps, chain))
  | _ -> type_error l (name ^ " expects at least 2 arguments")

(* Special builtins: typing depends on argument shapes. *)
and infer_special ctx l name ce arg_es =
  ignore ctx;
  let ty_args = List.map (fun e -> repr e.ety) arg_es in
  let with_coll c on_vec on_list on_set on_map on_other =
    match repr c with
    | TVec a -> on_vec a
    | TList a -> on_list a
    | TSet a -> on_set a
    | TMap (k, v) -> on_map k v
    | TString -> on_other TString
    | TSeq a -> on_list a
    | TVar _ ->
      let a = fresh_var () in
      unify l c (TSeq a);
      on_list a
    | t -> type_error l (Printf.sprintf "%s: unsupported collection type %s" name (string_of_ty t))
  in
  match name, ty_args with
  | ("keyword" | "symbol"), [ t ] ->
    unify l t TString;
    mk l (if name = "keyword" then TKeyword else TSymbol) (ECall (ce, arg_es))
  | ("keyword" | "symbol"), [ t1; t2 ] ->
    (* (keyword "ns" "name") -> :ns/name — Clojure 2-arg ctor *)
    unify l t1 TString;
    unify l t2 TString;
    mk l (if name = "keyword" then TKeyword else TSymbol) (ECall (ce, arg_es))
  | "kw-get", [ TKeyword; m ] | "kw-get", [ TKeyword; m; _ ] ->
    let vt = fresh_var () in
    unify l m (TMap (TKeyword, vt));
    let ret = if List.length ty_args = 3 then (unify l vt (List.nth ty_args 2); vt) else TOption vt in
    mk l ret (ECall (ce, arg_es))
  | "uncons", [ c ] ->
    let pair a = TOption (TTuple [ a; TSeq a ]) in
    let ret = with_coll c pair pair pair (fun k v -> pair (TTuple [ k; v ])) (fun _ -> pair TChar) in
    mk l ret (ECall (ce, arg_es))
  | "first", [ c ] ->
    let ret = with_coll c (fun a -> TOption a) (fun a -> TOption a) (fun a -> TOption a) (fun k v -> TOption (TTuple [ k; v ])) (fun _ -> TOption TChar) in
    mk l ret (ECall (ce, arg_es))
  | "next", [ c ] ->
    let ret = with_coll c (fun a -> TOption (TSeq a)) (fun a -> TOption (TSeq a)) (fun a -> TOption (TSeq a)) (fun k v -> TOption (TSeq (TTuple [ k; v ]))) (fun _ -> TOption (TSeq TChar)) in
    mk l ret (ECall (ce, arg_es))
  | "rest", [ c ] ->
    let ret = with_coll c (fun a -> TSeq a) (fun a -> TSeq a) (fun a -> TSeq a) (fun k v -> TSeq (TTuple [ k; v ])) (fun _ -> TSeq TChar) in
    mk l ret (ECall (ce, arg_es))
  | "seq", [ c ] ->
    (* Clojure (seq c): nil when empty, else the seq view *)
    let ret = with_coll c (fun a -> TOption (TSeq a)) (fun a -> TOption (TSeq a)) (fun a -> TOption (TSeq a)) (fun k v -> TOption (TSeq (TTuple [ k; v ]))) (fun _ -> TOption (TSeq TChar)) in
    mk l ret (ECall (ce, arg_es))
  | "lazy-seq", [ b ] ->
    let el = fresh_var () in
    (match repr b with
     | TOption s -> let _ = with_coll s (fun x -> unify l el x) (fun x -> unify l el x) (fun x -> unify l el x) (fun k v -> unify l el (TTuple [ k; v ])) (fun _ -> unify l el TChar) in ()
     | _ -> let _ = with_coll b (fun x -> unify l el x) (fun x -> unify l el x) (fun x -> unify l el x) (fun k v -> unify l el (TTuple [ k; v ])) (fun _ -> unify l el TChar) in ());
    mk l (TSeq el) (ECall (ce, arg_es))
  | "doall", [ c ] ->
    let ret = with_coll c (fun a -> TList a) (fun a -> TList a) (fun a -> TList a) (fun k v -> TList (TTuple [ k; v ])) (fun _ -> TList TChar) in
    mk l ret (ECall (ce, arg_es))
  | "dorun", [ c ] ->
    let _ = with_coll c (fun _ -> TUnit) (fun _ -> TUnit) (fun _ -> TUnit) (fun _ _ -> TUnit) (fun _ -> TUnit) in
    mk l TUnit (ECall (ce, arg_es))
  | "iterate", [ f; x ] ->
    let a = fresh_var () in
    unify l x a; unify l f (TFun ([ a ], a));
    mk l (TSeq a) (ECall (ce, arg_es))
  | "repeat", [ x ] ->
    mk l (TSeq x) (ECall (ce, arg_es))
  | "repeat", [ n; x ] ->
    unify l n TInt;
    mk l (TSeq x) (ECall (ce, arg_es))
  | "repeatedly", ([ f ] | [ _; f ]) ->
    (match ty_args with [ n; _ ] -> unify l n TInt | _ -> ());
    let a = fresh_var () in
    let params = match dimp f with TFun ([_], _) -> [TUnit] | _ -> [] in
    unify l f (TFun (params, a));
    mk l (TSeq a) (ECall (ce, arg_es))
  | "cycle", [ c ] ->
    let a = fresh_var () in
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    mk l (TSeq a) (ECall (ce, arg_es))
  | "interleave", [ c1; c2 ] ->
    let a = fresh_var () in
    let _ = with_coll c1 (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    let _ = with_coll c2 (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    mk l (TSeq a) (ECall (ce, arg_es))
  | "map-indexed", [ f; c ] ->
    let a = fresh_var () and b = fresh_var () in
    unify l f (TFun ([ TInt; a ], b));
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    mk l (TSeq b) (ECall (ce, arg_es))
  | "keep", [ f; c ] | "filter-map", [ f; c ] ->
    let a = fresh_var () and b = fresh_var () in
    unify l f (TFun ([ a ], TOption b));
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    mk l (TSeq b) (ECall (ce, arg_es))
  | "take-nth", [ n; c ] ->
    unify l n TInt;
    let a = fresh_var () in
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    mk l (TSeq a) (ECall (ce, arg_es))
  | ("partition" | "partition-all"), (_ :: _ as ns) ->
    let c = List.nth arg_es (List.length arg_es - 1) in
    List.iter (fun t -> unify l t TInt) (List.map (fun e -> e.ety) (List.filteri (fun i _ -> i < List.length arg_es - 1) arg_es));
    let a = fresh_var () in
    let _ = with_coll c.ety (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    ignore ns;
    mk l (TSeq (TSeq a)) (ECall (ce, arg_es))
  | "nthrest", [ c; n ] ->
    unify l n TInt;
    let a = fresh_var () in
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    mk l (TSeq a) (ECall (ce, arg_es))
  | "drop-last", [ n; c ] | "take-last", [ n; c ] ->
    unify l n TInt;
    let a = fresh_var () in
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    mk l (TSeq a) (ECall (ce, arg_es))
  | "split-at", [ n; c ] ->
    unify l n TInt;
    let a = fresh_var () in
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    mk l (TVec (TSeq a)) (ECall (ce, arg_es))
  | "split-with", [ f; c ] ->
    let a = fresh_var () in
    unify l f (TFun ([ a ], TBool));
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    mk l (TVec (TSeq a)) (ECall (ce, arg_es))
  | "reductions", [ f; init; c ] ->
    let a = fresh_var () in
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    unify l f (TFun ([ init; a ], init));
    mk l (TSeq init) (ECall (ce, arg_es))
  | "dedupe", [ c ] ->
    let a = fresh_var () in
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    mk l (TSeq a) (ECall (ce, arg_es))
  | "not-empty", [ c ] ->
    let a = fresh_var () in
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    mk l (TOption (TSeq a)) (ECall (ce, arg_es))
  | "count", [ c ] ->
    let _ = with_coll c (fun _ -> TInt) (fun _ -> TInt) (fun _ -> TInt) (fun _ _ -> TInt) (fun _ -> TInt) in
    mk l TInt (ECall (ce, arg_es))
  | "empty?", [ c ] ->
    let _ = with_coll c (fun _ -> TBool) (fun _ -> TBool) (fun _ -> TBool) (fun _ _ -> TBool) (fun _ -> TBool) in
    mk l TBool (ECall (ce, arg_es))
  | ("int" | "float"), [ x ] ->
    (* conversions are only defined on numeric/char/string/any inputs;
       anything else would emit an identity that claims the wrong type *)
    (match repr x with
     | TInt | TFloat | TChar | TString | TAny | TVar _ -> ()
     | t -> type_error l (Printf.sprintf "%s not supported on %s" name (string_of_ty t)));
    mk l (if name = "int" then TInt else TFloat) (ECall (ce, arg_es))
  | "name", [ x ] ->
    (match repr x with
     | TKeyword | TSymbol | TString | TAny | TVar _ -> ()
     | t -> type_error l (Printf.sprintf "name not supported on %s" (string_of_ty t)));
    mk l TString (ECall (ce, arg_es))
  | "contains?", [ c; x ] ->
    let ok = with_coll c (fun a -> unify l x a; true) (fun a -> unify l x a; true) (fun a -> unify l x a; true) (fun k _v -> unify l x k; true) (fun _ -> false) in
    if not ok then type_error l "contains? not supported on this type";
    mk l TBool (ECall (ce, arg_es))
  | "req!", [ m; k ] ->
    (* (req! m k): bare value or raise `missing key` — explicit
       non-option sibling of `get` *)
    let vt = fresh_var () in
    unify l m (TMap (k, vt));
    mk l vt (ECall (ce, arg_es))
  | "get", [ c; k ] | "get", [ c; k; _ ] ->
    let ret =
      (match repr c with
       | TAny ->
         (* As for an open receiver, named keys select the map operation.
            An integer cannot distinguish a map from an indexed collection. *)
         (match repr k with
          | TKeyword | TSymbol | TString -> TAny
          | _ -> type_error l "get: unsupported collection type any (annotate the collection for indexed lookup)")
       | TVar _ ->
         (* unknown coll: route by key type — int keys index seqs,
            anything else treats the coll as a map *)
         let a = fresh_var () in
         (match repr k with
          | TInt -> unify l c (TSeq a); a
          | kk -> unify l c (TMap (kk, a)); a)
       | _ ->
         with_coll c
           (fun a -> unify l k TInt; a)
           (fun a -> unify l k TInt; a)
           (fun a -> unify l k a; a)  (* sets: (get s x) -> x or nil; value type = elem *)
           (fun kk v -> unify l k kk; v)
           (fun _ -> type_error l "get not supported"))
    in
    let ret = if List.length ty_args = 3 then (unify l ret (List.nth ty_args 2); ret) else TOption ret in
    mk l ret (ECall (ce, arg_es))
  | "nth", [ c; i ] | "nth", [ c; i; _ ] ->
    (match repr c with
     | TTuple ts ->
       (match (List.nth arg_es 1).desc with
        | EInt idx when idx >= 0 && idx < List.length ts ->
          mk l (List.nth ts idx) (ECall (ce, arg_es))
        | EInt _ -> type_error l "tuple index out of range"
        | _ -> type_error l "tuple nth needs a literal int index")
     | _ ->
       unify l i TInt;
       let ret =
         if repr c = TAny then TAny else with_coll c (fun a -> a) (fun a -> a) (fun a -> a) (fun _ _ -> type_error l "nth not supported on map") (fun _ -> TChar)
       in
       (* a `nil` default is a sentinel — it must not participate in unify *)
       let ret =
         if List.length ty_args = 3 then
           (match (List.nth arg_es 2).desc with
            | ENil -> ()
            | _ -> unify l (List.nth ty_args 2) ret);
         ret
       in
       mk l ret (ECall (ce, arg_es)))
  | "tuple", xs -> mk l (TTuple xs) (ETuple arg_es)
  | "cons", [ x; c ] ->
    let a = fresh_var () in
    unify l x a;
    (match repr c with
     | TSeq e | TList e | TVec e | TSet e -> unify l a e
     | TMap (k, v) -> unify l a (TTuple [ k; v ])
     | TAny -> ()
     | TVar _ -> unify l c (TSeq a)
     | _ -> type_error l "cons: not a collection");
    mk l (TSeq a) (ECall (ce, arg_es))
  | "conj", c :: xs ->
    let ret =
      match repr c with
      | TSeq a -> List.iter (unify l a) xs; TSeq a
      | TVar _ ->
        (* unknown coll: keep the var open so a later concrete arg can pick
           vec/list/set; element types still get a shared unification var *)
        let e = fresh_var () in
        List.iter (unify l e) xs; c
      | _ ->
        with_coll c
          (fun a -> List.iter (unify l a) xs; TVec a)
          (fun a -> List.iter (unify l a) xs; TList a)
          (fun a -> List.iter (unify l a) xs; TSet a)
          (fun kk v ->
            List.iter
              (fun x ->
                match repr x with
                | TTuple [ tk; tv ] -> unify l tk kk; unify l tv v
                | TMap (k2, v2) -> unify l k2 kk; unify l v2 v
                (* a pair from any seqable ([k v] vec, seq, list, `any`)
                   destructures at runtime; components unbox to k/v *)
                | TVec _ | TSeq _ | TList _ | TAny -> ()
                | _ -> unify l x (TTuple [ kk; v ]))
              xs;
            TMap (kk, v))
          (fun _ -> type_error l "conj not supported")
    in
    mk l ret (ECall (ce, arg_es))
  | "assoc", c :: rest ->
    let ret =
      match repr c with
      | TVar _ ->
        (* unknown coll: keep the var open (vec/map decided by a later
           concrete use); check arity only so recursion accumulators work *)
        (match rest with
         | _ :: _ :: _ when List.length rest mod 2 = 0 -> ()
         | _ -> type_error l "assoc requires k/v pairs");
        c
      | _ ->
      with_coll c
        (fun a ->
          (match rest with
           | [ i; x ] -> unify l i TInt; unify l x a
           | _ -> type_error l "assoc on vector: (assoc v i x)");
          TVec a)
        (fun _ -> type_error l "assoc not supported on list")
        (fun _ -> type_error l "assoc not supported on set")
        (fun kk v ->
          let rec pairs = function
            | [] -> ()
            | [ _ ] -> type_error l "assoc requires k/v pairs"
            | k2 :: v2 :: r -> unify l k2 kk; unify l v2 v; pairs r
          in
          pairs rest;
          TMap (kk, v))
        (fun _ -> type_error l "assoc not supported")
    in
    mk l ret (ECall (ce, arg_es))
  | "dissoc", m :: ks ->
    (match repr m with
     | TMap (kk, v) -> List.iter (fun k -> unify l k kk) ks; mk l (TMap (kk, v)) (ECall (ce, arg_es))
     | TVar _ -> let kk = fresh_var () and v = fresh_var () in unify l m (TMap (kk, v)); mk l (TMap (kk, v)) (ECall (ce, arg_es))
     | _ -> type_error l "dissoc expects a map")
  | "map", [ f; c ] ->
    let a = fresh_var () and b = fresh_var () in
    unify l f (TFun ([ a ], b));
    let ret = with_coll c (fun x -> unify l a x; TSeq b) (fun x -> unify l a x; TSeq b) (fun x -> unify l a x; TSeq b) (fun k v -> unify l a (TTuple [ k; v ]); TSeq b) (fun _ -> unify l a TChar; TSeq b) in
    mk l ret (ECall (ce, arg_es))
  | "filter", [ f; c ] | "remove", [ f; c ] ->
    let a = fresh_var () in
    unify l f (TFun ([ a ], TBool));
    let ret = with_coll c (fun x -> unify l a x; TSeq a) (fun x -> unify l a x; TSeq a) (fun x -> unify l a x; TSeq a) (fun k v -> unify l a (TTuple [ k; v ]); TSeq (TTuple [ k; v ])) (fun _ -> unify l a TChar; TSeq TChar) in
    mk l ret (ECall (ce, arg_es))
  | "reduce", [ f; init; c ] ->
    let a = fresh_var () in
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    unify l f (TFun ([ init; a ], init));
    mk l init (ECall (ce, arg_es))
  | "mapv", [ f; c ] ->
    let a = fresh_var () and b = fresh_var () in
    unify l f (TFun ([ a ], b));
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    mk l (TVec b) (ECall (ce, arg_es))
  | "filterv", [ f; c ] ->
    let a = fresh_var () in
    unify l f (TFun ([ a ], TBool));
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    mk l (TVec a) (ECall (ce, arg_es))
  | "vec", [ c ] ->
    let a = with_coll c (fun x -> x) (fun x -> x) (fun x -> x) (fun _ _ -> type_error l "vec on map") (fun _ -> TChar) in
    mk l (TVec a) (ECall (ce, arg_es))
  | "set", [ c ] ->
    let a = with_coll c (fun x -> x) (fun x -> x) (fun x -> x) (fun _ _ -> type_error l "set on map") (fun _ -> TChar) in
    mk l (TSet a) (ECall (ce, arg_es))
  | "into", [ dst; src ] ->
    let a = fresh_var () in
    let ret =
      match repr dst with
      | TVec x -> unify l a x; TVec a
      | TList x -> unify l a x; TList a
      | TSeq x -> unify l a x; TSeq a
      | TSet x -> unify l a x; TSet a
      | TMap (kk, vv) ->
        (* map destination: source elements are [k v] pairs (vec, list or
           tuple shape) or a source map's entries; key/value types unify
           with the pair components. *)
        let pair el =
          (match repr el with
           | TVec x | TList x -> unify l x kk; unify l x vv
           | TTuple [ x; y ] -> unify l x kk; unify l y vv
           | TAny -> ()
           | _ -> type_error l "into: map destination expects pair elements")
        in
        let _ = with_coll src pair pair pair (fun k v -> unify l kk k; unify l vv v) (fun _ -> type_error l "into: not a collection") in
        TMap (kk, vv)
      | TVar _ -> unify l dst (TVec a); TVec a
      | _ -> type_error l "into expects a collection destination"
    in
    let _ =
      match repr dst with
      | TMap _ -> ()  (* already constrained by the pair check above *)
      | _ -> with_coll src (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar)
    in
    mk l ret (ECall (ce, arg_es))
  | "take", [ n; c ] | "drop", [ n; c ] ->
    unify l n TInt;
    (* lazy in Clojure: always a seq view *)
    let a = fresh_var () in
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    mk l (TSeq a) (ECall (ce, arg_es))
  | "apply", [ f; xs ] ->
    let ret = fresh_var () in
    (match repr f with
     | TFun (ts, r) ->
       (match List.rev ts with
        | last :: _ ->
          (* any seqable last argument; when f ends in a `& rest` (TList)
             parameter the spread elements are its items *)
          let elem_t = match repr last with TList a -> a | t -> t in
          let _ = with_coll xs (fun x -> unify l x elem_t) (fun x -> unify l x elem_t) (fun x -> unify l x elem_t)
                    (fun _ _ -> type_error l "apply: not a sequence") (fun _ -> unify l TChar elem_t) in
          unify l ret r
        | [] -> type_error l "apply: arity mismatch");
       mk l ret (ECall (ce, arg_es))
     | _ -> type_error l "apply: not a function")
  | "range", _ ->
    List.iter (fun t -> unify l t TInt) ty_args;
    mk l (TSeq TInt) (ECall (ce, arg_es))
  | "concat", _ ->
    (* lazy concat of seqables *)
    let a = fresh_var () in
    List.iter
      (fun t ->
        let _ = with_coll t (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x)
                  (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
        ())
      ty_args;
    mk l (TSeq a) (ECall (ce, arg_es))
  | "merge", _ :: _ ->
    let kk = fresh_var () and v = fresh_var () in
    List.iter (fun t -> unify l t (TMap (kk, v))) ty_args;
    mk l (TMap (kk, v)) (ECall (ce, arg_es))
  | "list", _ ->
    let a = fresh_var () in
    List.iter (fun t -> unify l t a) ty_args;
    mk l (TList a) (EListLit arg_es)
  | "select-keys", [ m; ks ] ->
    let kk = fresh_var () and v = fresh_var () in
    unify l m (TMap (kk, v));
    (match repr ks with
     | TList k2 | TVec k2 | TSet k2 -> unify l kk k2
     | TVar _ -> unify l ks (TList kk)
     | _ -> type_error l "select-keys: key list must be a seqable collection");
    mk l (TMap (kk, v)) (ECall (ce, arg_es))
  | "update", [ m; k; f ] | "update", [ m; k; f; _ ] ->
    let kk = fresh_var () and v = fresh_var () in
    unify l m (TMap (kk, v));
    unify l k kk;
    unify l f (TFun ([ v ], v));
    (match arg_es with [ _; _; _; d ] -> unify l d.ety v | _ -> ());
    mk l (TMap (kk, v)) (ECall (ce, arg_es))
  | "get-in", [ m; ks ] | "get-in", [ m; ks; _ ] ->
    unify l m (TMap (TKeyword, TAny));
    (match repr ks with
     | TList k2 | TVec k2 -> unify l TKeyword k2
     | TVar _ -> unify l ks (TList TKeyword)
     | _ -> type_error l "get-in: path must be a list/vector of keywords");
    (match ty_args with
     | [ _; _; d ] -> unify l d TAny; mk l TAny (ECall (ce, arg_es))
     | _ -> mk l (TOption TAny) (ECall (ce, arg_es)))
  | "update-in", [ m; ks; f2 ] | "update-in", [ m; ks; f2; _ ] ->
    unify l m (TMap (TKeyword, TAny));
    (match repr ks with
     | TList k2 | TVec k2 -> unify l TKeyword k2
     | TVar _ -> unify l ks (TList TKeyword)
     | _ -> type_error l "update-in: path must be a list/vector of keywords");
    unify l f2 (TFun ([ TAny ], TAny));
    mk l (TMap (TKeyword, TAny)) (ECall (ce, arg_es))
  | "assoc-in", [ m; ks; v2 ] ->
    unify l m (TMap (TKeyword, TAny));
    (match repr ks with
     | TList k2 | TVec k2 -> unify l TKeyword k2
     | TVar _ -> unify l ks (TList TKeyword)
     | _ -> type_error l "assoc-in: path must be a list/vector of keywords");
    unify l v2 TAny;
    mk l (TMap (TKeyword, TAny)) (ECall (ce, arg_es))
  | "partial", f :: fixed ->
    let x = fresh_var () and r = fresh_var () in
    unify l f (TFun (fixed @ [ x ], r));
    mk l (TFun ([ x ], r)) (ECall (ce, arg_es))
  | "mapcat", [ f; c ] ->
    let a = fresh_var () and b = fresh_var () and br = fresh_var () in
    unify l f (TFun ([ a ], br));
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    (match repr br with
     | TList x | TVec x | TSet x | TSeq x -> unify l x b
     | TMap (k, v) -> unify l b (TTuple [ k; v ])
     | TString -> unify l TChar b
     | TAny -> unify l b TAny
     | TVar _ -> unify l br (TSeq b)
     | _ -> type_error l "mapcat: fn must return a collection");
    mk l (TSeq b) (ECall (ce, arg_es))
  | "reverse", [ c ] ->
    let a = fresh_var () in
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    mk l (TSeq a) (ECall (ce, arg_es))
  | "distinct", [ c ] ->
    let a = fresh_var () in
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    mk l (TSeq a) (ECall (ce, arg_es))
  | "second", [ c ] ->
    let ret = with_coll c (fun a -> TOption a) (fun a -> TOption a) (fun a -> TOption a) (fun _ _ -> TOption TAny) (fun _ -> TOption TChar) in
    mk l ret (ECall (ce, arg_es))
  | "last", [ c ] ->
    let ret = with_coll c (fun a -> TOption a) (fun a -> TOption a) (fun a -> TOption a) (fun _ _ -> TOption TAny) (fun _ -> TOption TChar) in
    mk l ret (ECall (ce, arg_es))
  | "butlast", [ c ] ->
    let a = fresh_var () in
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun _ _ -> type_error l "butlast on map") (fun _ -> unify l a TChar) in
    mk l (TSeq a) (ECall (ce, arg_es))
  | "min", [ a; b ] | "max", [ a; b ] ->
    let nty = if match repr a with TFloat -> true | _ -> (match repr b with TFloat -> true | _ -> false) then TFloat else TInt in
    unify l a nty; unify l b nty;
    mk l nty (ECall (ce, arg_es))
  | "every?", [ f; c ] | "some", [ f; c ] ->
    let a = fresh_var () in
    unify l f (TFun ([ a ], TBool));
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    mk l TBool (ECall (ce, arg_es))
  | "take-while", [ f; c ] | "drop-while", [ f; c ] ->
    let a = fresh_var () in
    unify l f (TFun ([ a ], TBool));
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun k v -> unify l a (TTuple [ k; v ])) (fun _ -> unify l a TChar) in
    mk l (TSeq a) (ECall (ce, arg_es))
  | "zipmap", [ ks; vs ] ->
    (* seqable args like everywhere else; emit lists them *)
    let kk = fresh_var () and v = fresh_var () in
    let _ = with_coll ks (fun x -> unify l kk x) (fun x -> unify l kk x) (fun x -> unify l kk x) (fun _ _ -> type_error l "zipmap on map") (fun _ -> unify l kk TChar) in
    let _ = with_coll vs (fun x -> unify l v x) (fun x -> unify l v x) (fun x -> unify l v x) (fun _ _ -> type_error l "zipmap on map") (fun _ -> unify l v TChar) in
    mk l (TMap (kk, v)) (ECall (ce, arg_es))
  | "sort", [ c ] ->
    let a = fresh_var () in
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun _ _ -> type_error l "sort on map") (fun _ -> unify l a TChar) in
    mk l (TSeq a) (ECall (ce, arg_es))
  | "sort", [ cmp; c ] ->
    let a = fresh_var () in
    unify l cmp (TFun ([ a; a ], TInt));
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun _ _ -> type_error l "sort on map") (fun _ -> unify l a TChar) in
    mk l (TSeq a) (ECall (ce, arg_es))
  | "sort-by", [ f; c ] ->
    let a = fresh_var () and k = fresh_var () in
    unify l f (TFun ([ a ], k));
    let _ = with_coll c (fun x -> unify l a x) (fun x -> unify l a x) (fun x -> unify l a x) (fun _ _ -> type_error l "sort-by on map") (fun _ -> unify l a TChar) in
    mk l (TSeq a) (ECall (ce, arg_es))
  | "read-line", [] -> mk l (TOption TString) (ECall (ce, arg_es))
  | "argv", [] -> mk l (TList TString) (ECall (ce, arg_es))
  | "now-ms", [] -> mk l TInt (ECall (ce, arg_es))
  | ("str" | "println" | "print" | "pr-str"), _ ->
    let ret = if name = "str" || name = "pr-str" then TString else TUnit in
    mk l ret (ECall (ce, arg_es))
  | "swap!", [ a; f ] ->
    let at = fresh_var () in
    unify l a (TAtom at); unify l f (TFun ([ at ], at));
    mk l at (ECall (ce, arg_es))
  | _ -> type_error l (Printf.sprintf "%s: bad arguments (%d given)" name (List.length ty_args))
