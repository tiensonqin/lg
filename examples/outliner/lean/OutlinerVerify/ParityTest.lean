import OutlinerVerify.Core
namespace Outliner

-- same scenario in the hand-written model: insert a, insert b after a,
-- insert c under a, indent c under... build via ops
def scenario : List Op :=
  [ .insert rootUuid none "a" "A"
  , .insert rootUuid (some "a") "b" "B"
  , .insert "a" none "c" "C"
  , .indent "b"
  , .outdent "c"
  ]

def result := (Doc.empty.run scenario).uuids

#eval result
#eval Node.uuidsL (Doc.empty.run scenario).roots
end Outliner
