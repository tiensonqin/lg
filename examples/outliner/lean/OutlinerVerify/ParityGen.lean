-- same scenario replayed in the GENERATED model
namespace Outliner_v

def insert (parent : String) (after : Option String) (uuid content : String) : Op :=
  Op.op_insert parent after uuid content

def scenario : List Op :=
  [ insert root_uuid none "a" "A"
  , insert root_uuid (some "a") "b" "B"
  , insert "a" none "c" "C"
  , Op.op_indent "b"
  , Op.op_outdent "c"
  ]

def result := doc_uuids (doc_run empty_doc scenario)

#eval result
end Outliner_v
