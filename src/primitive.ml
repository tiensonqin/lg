(* A primitive's default signature also describes its first-class form.
   Additional arities are available at direct call sites. *)
open Typ

type parameter = Value of ty | Collection | Arbitrary
type implementation =
  | Function of string
  | Join
  | Predicate of (ty -> bool) * string list

type signature = {
  parameters : parameter list;
  result : ty;
  implementation : implementation;
}

let fixed args result code =
  { parameters = List.map (fun t -> Value t) args; result;
    implementation = Function code }

let strings =
  let unary = fixed [TString] and binary = fixed [TString; TString] in
  let join parameters = { parameters; result = TString; implementation = Join } in
  [ "trim", [unary TString "String.trim"]
  ; "triml", [unary TString "Lg_rt.triml"]
  ; "trimr", [unary TString "Lg_rt.trimr"]
  ; "upper-case", [unary TString "String.uppercase_ascii"]
  ; "lower-case", [unary TString "String.lowercase_ascii"]
  ; "blank?", [unary TBool "Lg_rt.str_blank"]
  ; "includes?", [binary TBool "Lg_rt.str_contains"]
  ; "starts-with?", [binary TBool "(fun s prefix -> String.starts_with ~prefix s)"]
  ; "ends-with?", [binary TBool "(fun s suffix -> String.ends_with ~suffix s)"]
  ; "split", [binary (TList TString) "(fun s sep -> Lg_rt.split_on sep s)"]
  ; "replace", [fixed [TString; TString; TString] TString
                  "(fun s m r -> Lg_rt.str_replace_lit m r s)"]
  ; "subs", [fixed [TString; TInt] TString
               "(fun s i -> String.sub s i (String.length s - i))";
             fixed [TString; TInt; TInt] TString
               "(fun s i j -> String.sub s i (j - i))"]
  ; "join", [join [Collection]; join [Value TString; Collection]]
  ]

(* Static type tests and dynamic pattern matches use the same entries for
   calls and callbacks. Anonymous functions keep their argument strict. *)
let predicates =
  let test name matches tags =
    name, [{ parameters = [Arbitrary]; result = TBool;
             implementation = Predicate (matches, tags) }]
  in
  let int_test name code = name, [fixed [TInt] TBool code] in
  [ test "int?" ((=) TInt) ["DInt _"]
  ; test "float?" ((=) TFloat) ["DFloat _"]
  ; test "bool?" ((=) TBool) ["DBool _"]
  ; test "char?" ((=) TChar) ["DChar _"]
  ; test "string?" ((=) TString) ["DStr _"]
  ; test "keyword?" ((=) TKeyword) ["DKw _"]
  ; test "symbol?" ((=) TSymbol) ["DSym _"]
  ; test "unit?" ((=) TUnit) ["DUnit"]
  ; test "list?" (function TList _ -> true | _ -> false) ["DList _"]
  ; test "vec?" (function TVec _ -> true | _ -> false) ["DVec _"]
  ; test "set?" (function TSet _ -> true | _ -> false) ["DSet _"]
  ; test "map?" (function TMap _ -> true | _ -> false) ["DMap _"]
  ; test "seq?" (function TList _ | TSeq _ -> true | _ -> false) ["DList _"]
  ; test "coll?" (function TList _ | TVec _ | TMap _ | TSet _ -> true | _ -> false)
      ["DVec _"; "DList _"; "DMap _"; "DSet _"]
  ; test "number?" (function TInt | TFloat -> true | _ -> false) ["DInt _"; "DFloat _"]
  ; test "fn?" (function TFun _ -> true | _ -> false) []
  ; int_test "zero?" "(fun x -> x = 0)"
  ; int_test "pos?" "(fun x -> x > 0)"
  ; int_test "neg?" "(fun x -> x < 0)"
  ; int_test "even?" "(fun x -> x mod 2 = 0)"
  ; int_test "odd?" "(fun x -> x mod 2 <> 0)"
  ]

let table = Hashtbl.of_seq (List.to_seq (strings @ predicates))
let find = Hashtbl.find_opt table
let mem = Hashtbl.mem table
let signatures = Hashtbl.find table

let default_type signature =
  let param = function Value t -> t | Collection | Arbitrary -> fresh_var () in
  TFun (List.map param signature.parameters, signature.result)

let select loc name signatures arity =
  match List.find_opt (fun s -> List.length s.parameters = arity) signatures with
  | Some s -> s
  | None -> type_error loc (Printf.sprintf "%s: bad arguments (%d given)" name arity)

let check_parameter name loc actual = function
  | Arbitrary -> ()
  | Value t -> unify loc actual t
  | Collection ->
    match repr actual with
    | TList _ | TSeq _ | TVec _ | TMap _ | TSet _ | TString | TAny -> ()
    | TVar _ -> unify loc actual (TSeq (fresh_var ()))
    | _ -> type_error loc (name ^ " expects a collection")

let check loc name signatures args =
  let s = select loc name signatures (List.length args) in
  List.iter2 (fun (arg : Ast.expr) -> check_parameter name arg.loc arg.ety)
    args s.parameters;
  s.result

let check_value loc name ty =
  match find name, repr ty with
  | Some (s :: _), TFun (args, _) ->
    List.iter2 (check_parameter name loc) args s.parameters
  | _ -> ()
