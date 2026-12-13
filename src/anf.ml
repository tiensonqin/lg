(* Normalize typed strict operands before mode inference. Each expression
   owns its own bindings, so a branch, handler or delayed body cannot be
   evaluated by its parent. *)
open Ast

let update = function
  | EBuiltin ("conj" | "assoc" | "dissoc" | "disj" | "into" | "pop" | "update") -> true
  | _ -> false

let rec normalize self e =
  let bindings = ref [] in
  let nested = normalize self in
  let bind init =
    let b = fresh_binder "anf" in
    b.bty <- init.ety;
    b.bused <- 1;
    bindings := (b, init) :: !bindings;
    mk init.loc init.ety (ELocal b)
  in
  let operand ?(chain = false) x =
    let x = nested x in
    (* The final strict operation can stay in place if the caller uses
       it once. Expose the spine to builder fusion and tail recursion. *)
    let rec finish x =
      match x.desc with
      | ELet (bs, body) when chain ->
        bindings := List.rev_append bs !bindings;
        finish body
      | ECall (f, _) when chain && update f.desc -> x
      | _ -> if is_value x then x else bind x
    in
    finish x
  in
  let strict x = operand x in
  let oarg = function
    | OPos (t, x) -> OPos (t, strict x)
    | OLbl (n, t, x) -> OLbl (n, t, strict x)
    | OOpt (n, t, x) -> OOpt (n, t, strict x)
  in
  let desc = match e.desc with
    | EFun fn -> EFun { fn with body = normalize fn.fself fn.body }
    | ECall (({ desc = EBuiltin "lazy-seq"; _ } as f), [body]) ->
      ECall (f, [nested body])
    | ECall (f, args) ->
      let f = strict f in
      let recurse = match f.desc, self with
        | ELocal b, Some sb -> b.bid = sb.bid
        | _ -> false
      in
      let rec arguments first = function
        | [] -> []
        | x :: xs ->
          let chain = (recurse || (first && update f.desc)) && List.for_all is_value xs in
          let x = operand ~chain x in
          x :: arguments false xs
      in
      ECall (f, arguments true args)
    | EOCamlCall (f, args) ->
      let f = strict f in
      EOCamlCall (f, List.map oarg args)
    | EOcamlGet (x, field) -> EOcamlGet (strict x, field)
    | EIf (c, t, f) -> EIf (nested c, nested t, nested f)
    | EDo xs -> EDo (List.map nested xs)
    | ELet (bs, body) -> ELet (List.map (fun (b, x) -> b, nested x) bs, nested body)
    | ETuple xs -> ETuple (List.map strict xs)
    | EVecLit xs -> EVecLit (List.map strict xs)
    | EListLit xs -> EListLit (List.map strict xs)
    | ESetLit xs -> ESetLit (List.map strict xs)
    | EMapLit kvs -> EMapLit (List.map (fun (k, v) -> let k = strict k in k, strict v) kvs)
    | EMatchOpt (x, b, t, f) -> EMatchOpt (nested x, b, nested t, nested f)
    | EDynVec (x, b, t, f) -> EDynVec (nested x, b, nested t, nested f)
    | EDynMap (x, b, t, f) -> EDynMap (nested x, b, nested t, nested f)
    | EVariant (x, n, bs, t, f) -> EVariant (nested x, n, bs, nested t, nested f)
    | EOpt (Some x) -> EOpt (Some (nested x))
    | EBox x -> EBox (strict x)
    | EUnbox (x, t) -> EUnbox (strict x, t)
    | EUnboxOpt (x, t) -> EUnboxOpt (strict x, t)
    | ETry (body, catch, finally) ->
      let handler = function
        | CatchAll (b, h) -> CatchAll (b, nested h)
        | CatchPat (c, bs, h) -> CatchPat (c, bs, nested h)
      in
      ETry (nested body, Option.map handler catch, Option.map nested finally)
    | (EInt _ | EFloat _ | EBool _ | EChar _ | EStr _ | EKeyword _ | ESymbol _
      | ENil | ELocal _ | EGlobal _ | EBuiltin _ | EOpt None) as desc -> desc
  in
  let body = { e with desc } in
  match !bindings with
  | [] -> body
  | bs -> mk e.loc e.ety (ELet (List.rev bs, body))

let transform_module m =
  let top = function
    | TDef d -> TDef { d with texpr = normalize None d.texpr }
    | TEffect e -> TEffect (normalize None e)
    | t -> t
  in
  m.tops <- List.map top m.tops;
  m.effects <- List.map (normalize None) m.effects
