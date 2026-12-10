import OutlinerVerify.Core
open Outliner

def renderL : List Node → Nat → List String
  | [], _ => []
  | ⟨u, c, cs⟩ :: ns, d =>
    (String.pushn "" ' ' d ++ "- " ++ c) :: (renderL cs (d+2)) ++ renderL ns d

def render (d : Doc) : String :=
  String.intercalate "\n" (renderL d.roots 0)

-- mirror the lg test scenario exactly
def t4 := Doc.empty
  |>.insert rootUuid none "a" "a"
  |>.insert rootUuid (some "a") "b" "b"
  |>.insert "b" none "c" "c"
  |>.insert rootUuid (some "b") "d" "d"

#eval render t4
#eval render (t4.indent "d")
#eval render ((t4.indent "d").outdent "d")
#eval render (t4.move "d" true)   -- move up
#eval render (t4.move "d" true |>.move "a" false)  -- then move a down
#eval render (t4.move "d" true |>.move "a" false |>.delete "b")
#eval render (t4.move "d" true |>.move "a" false |>.delete "b" |>.save "a" "a edited")
