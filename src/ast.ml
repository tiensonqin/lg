(* Typed AST: produced by analysis + HM inference, consumed by the mode
   inference pass and the OCaml emitter. *)

open Syntax
open Typ

type mode = Local | Owned | Shared

let string_of_mode = function Local -> "local" | Owned -> "owned" | Shared -> "shared"

type binder = {
  bname : string;
  bid : int;
  mutable bty : ty;
  mutable bmode : mode;      (* inferred later by Modes *)
  mutable bused : int;       (* use count; set by Modes *)
  mutable blit : bool;       (* bound init was a fresh collection literal *)
}

type func = {
  fname : string option;
  fself : binder option;      (* named fn bound to itself for recursion *)
  params : binder list;
  variadic : binder option;  (* [& rest] *)
  body : expr;
  mutable fescapes : bool;   (* set by Modes: does this fn escape its region *)
}

and expr = {
  loc : loc;
  mutable ety : ty;
  mutable emode : mode;      (* allocation-site mode; Shared until Modes runs *)
  desc : edesc;
}

and edesc =
  | EInt of int
  | EFloat of float
  | EBool of bool
  | EChar of char
  | EStr of string
  | EKeyword of string
  | ESymbol of string
  | ENil
  | ELocal of binder
  | EGlobal of string * string * string  (* ocaml module path, name, lg2 name *)
  | EBuiltin of string                    (* resolved builtin call *)
  | EFun of func
  | ECall of expr * expr list
  | EIf of expr * expr * expr
  | EDo of expr list
  | ELet of (binder * expr) list * expr
  | ETuple of expr list
  | EVecLit of expr list
  | EListLit of expr list
  | EMapLit of (expr * expr) list
  | ESetLit of expr list
  | EMatchOpt of expr * binder * expr * expr  (* if-let/when-let: match opt with Some b -> t | None -> e *)
  | EUnbox of expr * ty      (* ^T on an any-typed value: runtime-checked unbox *)
  | EUnboxOpt of expr * ty   (* ^(option T) on an any-option: unbox inside *)
  | EOpt of expr option                     (* (Some e) / None *)
  | EBox of expr                            (* concrete expr widened to `any`: deep-box at emit *)
  | EDynVec of expr * binder * expr * expr (* match on `any`: DVec b -> t | _ -> e *)
  | EDynMap of expr * binder * expr * expr (* match on `any`: DMap b -> t | _ -> e *)
  | EVariant of expr * string * binder list * expr * expr
    (* match se with Mod.Ctor (b..) -> t | _ -> e *)
  | ETry of expr * try_catch option * expr option
    (* try body [with catch] [finally cleanup] *)
  | EOCamlCall of expr * oarg list
    (* direct OCaml library call: positional args plus `~lbl:e` / `~opt:e`
       (optional params supplied by value emit as ~opt:v) in source
       order *)
  | EOcamlGet of expr * string
    (* record label access on an opaque handle: `x/lbl r` -> `r.lbl` *)

and try_catch =
  | CatchAll of binder * expr
    (* (catch e h…) — binds the OCaml exn as an opaque `exn` handle *)
  | CatchPat of string * binder list * expr
    (* (catch (Ctor a…) h…) — OCaml `with` pattern; a non-matching
       exception re-raises *)

(* one argument of an ocaml.* call, with the callee's parameter type for
   dyn-boundary conversion *)
and oarg =
  | OPos of ty * expr
  | OLbl of string * ty * expr
  | OOpt of string * ty * expr

let binder_id = ref 0
let fresh_binder name = incr binder_id; { bname = name; bid = !binder_id; bty = TUnit; bmode = Shared; bused = 0; blit = false }

(* Syntactic values can be generalized and may remain inline as strict
   operands. Conversions can fail or realize a sequence, so are computations. *)
let rec is_value e =
  match e.desc with
  | EInt _ | EFloat _ | EBool _ | EChar _ | EStr _ | EKeyword _ | ESymbol _
  | ENil | ELocal _ | EGlobal _ | EBuiltin _ | EFun _ | EOpt None -> true
  | ETuple xs | EVecLit xs | EListLit xs | ESetLit xs -> List.for_all is_value xs
  | EMapLit kvs -> List.for_all (fun (k, v) -> is_value k && is_value v) kvs
  | EOpt (Some x) -> is_value x
  | _ -> false

let is_lit e =
  match e.desc with
  | EVecLit _ | EListLit _ | EMapLit _ | ESetLit _ | ETuple _ -> true
  | _ -> false

let mk loc ty desc = { loc; ety = ty; emode = Shared; desc }

let oarg_expr = function OPos (_, e) | OLbl (_, _, e) | OOpt (_, _, e) -> e

(* A top-level definition in a module. *)
type topdef = {
  tname : string;
  tloc : loc;
  mutable tsch : scheme;
  texpr : expr;
  tis_fn : bool;
  mutable tmode : mode;
  mutable timplicit : ty option;  (* ^{implicit T} on the def name *)
  tdoc : string option;           (* "doc" form after the name *)
  tterm : form list option;  (* ^{:termination (..)} measure exprs *)
  tdecr : string option;            (* ^{:decreasing ".."} tactic script *)
}

(* FFI selector: OCaml `external` stub, ctypes dynamic symbol, or
   a JavaScript binding (melange emit). *)
type js_kind = JCall | JNew | JSend | JGet | JSet
type js_ret = JDirect | JUndefined | JNull | JNullable
type js_spec = {
  jsym : string;
  jkind : js_kind;
  jmodule : string option;
  jscope : string list;
  jret : js_ret;
}
type ffi_sel = FOcaml of string | FNative of string | FJs of js_spec

(* A top-level module item, in source order. *)
type top =
  | TDef of topdef
  | TExtern of loc * string  (* (extern-type name) — opaque handle type *)
  | TFfi of loc * string * ty list * ty * ffi_sel * string option
    (* (ffi name [args] ret {selector [:library path]}) *)
  | TVariant of loc * string * ty list * (string * (string * ty) list) list * string option
  | TEffect of expr                         (* non-def top form, run in source order *)
    (* (defvariant (name params...) (ctor [f ty]...) ...) — ty params are
       shared TVar instances across all ctor field types *)

type modl = {
  mname : string;          (* lg2 namespace, e.g. "foo.util" *)
  ocaml_name : string;     (* emitted OCaml module, e.g. "Foo_util" *)
  mpath : string;
  mutable requires : (string * string) list;  (* alias -> lg2 ns *)
  mutable tops : top list;
  mutable effects : expr list;                (* top-level non-def forms, run at init *)
  iface_only : bool;                          (* satisfied by an .lgi with no .lg *)
  mutable uses_ctypes : bool;                 (* any :native ffi declaration *)
}

(* chainable update ops for FBIP builder lowering (emit.ml) *)
type cop =
  | CPush of expr | CSet of expr * expr | CUpd of expr * expr | CPop | CExt of expr
  | CPut of expr * expr | CDrop of expr | CUpdMap of expr * expr | CPair of expr | CMExt of expr
  | CAdd of expr | CDel of expr | CSExt of expr

let global_refs module_name e =
  let rec refs_in acc e =
    let acc =
      match e.desc with
      | EGlobal (mp, _n, lgn) -> if mp = module_name then lgn :: acc else acc
      | _ -> acc
    in
    match e.desc with
    | EInt _ | EFloat _ | EBool _ | EChar _ | EStr _ | EKeyword _ | ESymbol _
    | ENil | ELocal _ | EGlobal _ | EBuiltin _ -> acc
    | EFun fn -> refs_in acc fn.body
    | ECall (c, xs) -> List.fold_left refs_in (refs_in acc c) xs
    | EOCamlCall (c, oas) ->
      List.fold_left (fun a oa -> refs_in a (oarg_expr oa)) (refs_in acc c) oas
    | EIf (a, x, y) -> refs_in (refs_in (refs_in acc a) x) y
    | EDo xs -> List.fold_left refs_in acc xs
    | ELet (bs, x) -> List.fold_left (fun a (_, ex) -> refs_in a ex) (refs_in acc x) bs
    | ETuple xs | EVecLit xs | EListLit xs | ESetLit xs -> List.fold_left refs_in acc xs
    | EMapLit ps -> List.fold_left (fun a (k, v) -> refs_in (refs_in a k) v) acc ps
    | EMatchOpt (a, _, x, y) | EDynVec (a, _, x, y) | EDynMap (a, _, x, y) ->
      refs_in (refs_in (refs_in acc a) x) y
    | EUnbox (a, _) | EUnboxOpt (a, _) | EBox a | EOcamlGet (a, _) -> refs_in acc a
    | EOpt (Some a) -> refs_in acc a
    | EOpt None -> acc
    | EVariant (a, _, _, x, y) -> refs_in (refs_in (refs_in acc a) x) y
    | ETry (b', c, f) ->
      let acc = refs_in acc b' in
      let acc =
        (match c with
         | Some (CatchAll (_, h) | CatchPat (_, _, h)) -> refs_in acc h
         | None -> acc)
      in
      (match f with Some fe -> refs_in acc fe | None -> acc)
  in
  refs_in [] e
