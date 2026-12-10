/-
Core.lean — hand-written Lean 4 target model for the lg outliner core.

Pins down the verification-friendly shape BEFORE the lg→Lean emitter
exists. Everything here is intended to be *generatable*: inductive types,
structurally recursive functions, the state machine (`Op`/`step`/`run`).

Uniform architecture: every operation is expressed through ONE recursion
combinator, `deepMapList pred f` — apply `f` to the outermost sibling
list (at any depth, root list included) where `pred` holds, recurse
deeper everywhere else. On valid documents the match is unique.
-/
namespace Outliner

inductive Node where
  | mk (uuid content : String) (children : List Node)
  deriving Repr

def Node.uuid : Node → String
  | ⟨u, _, _⟩ => u

def Node.uuids : Node → List String
  | ⟨u, _, cs⟩ => u :: (cs.map Node.uuids).flatten

def Node.uuidsL : List Node → List String
  | [] => []
  | n :: ns => n.uuids ++ Node.uuidsL ns

structure Doc where
  roots : List Node
  deriving Repr

def Doc.uuids (d : Doc) : List String := Node.uuidsL d.roots

/-- The safety invariant: no uuid appears twice anywhere in the document.
    On a rose tree this single property implies acyclicity, single
    parentage and reference completeness. -/
def Doc.valid (d : Doc) : Prop := d.uuids.Nodup

/-! ## sibling-list primitives -/

/-- True when some direct element of the list carries uuid u. -/
def hasUuid (u : String) : List Node → Bool
  | [] => false
  | n :: ns => if n.uuid = u then true else hasUuid u ns

/-- Remove the first node with this uuid. -/
def removeUuid (u : String) : List Node → List Node
  | [] => []
  | n :: ns => if n.uuid = u then ns else n :: removeUuid u ns

/-- Insert xnode right after the node with uuid a. -/
def insertAfterUuid (a : String) (xnode : Node) : List Node → List Node
  | [] => [xnode]
  | n :: ns =>
    if n.uuid = a then n :: xnode :: ns
    else n :: insertAfterUuid a xnode ns

/-- Swap the node with uuid u with its predecessor (up = true) or
    successor; identity at the boundary or when absent. -/
def swapUuid (u : String) (up : Bool) : List Node → List Node
  | [] => []
  | n1 :: n2 :: rest =>
    if (up = false ∧ n1.uuid = u) ∨ (up = true ∧ n2.uuid = u) then n2 :: n1 :: rest
    else n1 :: swapUuid u up (n2 :: rest)
  | l => l

/-- Indent edit on a sibling list: make the node with uuid `u` the last
    child of its previous sibling. No-op when first or absent. -/
def indentEdit (u : String) : List Node → List Node
  | [] => []
  | prev :: n :: rest =>
    if n.uuid = u then
      match prev with
      | ⟨pu, pc, pcs⟩ => ⟨pu, pc, pcs ++ [n]⟩ :: rest
    else prev :: indentEdit u (n :: rest)
  | l => l

/-- Outdent edit on a sibling list: the first node `p` in this list that
    has `u` among its children loses `u`, and the u-node is reinserted
    right after `p` in this list. -/
def outdentEdit (u : String) : List Node → List Node
  | [] => []
  | n :: ns =>
    match n with
    | ⟨pu, pc, pcs⟩ =>
      if hasUuid u pcs then
        match pcs.find? (fun x => x.uuid = u) with
        | some unode => ⟨pu, pc, removeUuid u pcs⟩ :: unode :: ns
        | none => n :: ns
      else n :: outdentEdit u ns

/-- True when some direct element of the list has u among its children
    (i.e. this list contains u's parent). -/
def hasParentOf (u : String) : List Node → Bool
  | [] => false
  | ⟨ _, _, pcs⟩ :: ns => if hasUuid u pcs then true else hasParentOf u ns

/-! ## the universal recursion combinator -/

/- Apply `f` to the outermost sibling list where `pred` holds; recurse
   deeper everywhere else. The document root list is the first list
   tested, so top-level occurrences are covered. -/
mutual
def deepMapList (pred : List Node → Bool) (f : List Node → List Node) : List Node → List Node
  | [] => []
  | n :: ns =>
    if pred (n :: ns) then f (n :: ns)
    else deepMapNode pred f n :: deepMapList pred f ns

def deepMapNode (pred : List Node → Bool) (f : List Node → List Node) : Node → Node
  | ⟨u, c, cs⟩ => ⟨u, c, deepMapList pred f cs⟩
end

mutual
def mapChildrenOfL (target : String) (f : List Node → List Node) : List Node → List Node
  | [] => []
  | n :: ns => mapChildrenOf target f n :: mapChildrenOfL target f ns

def mapChildrenOf (target : String) (f : List Node → List Node) : Node → Node
  | ⟨u, c, cs⟩ =>
    if u = target then ⟨u, c, f cs⟩
    else ⟨u, c, mapChildrenOfL target f cs⟩
end

/-! ## operations on documents -/

/-- The invisible document root's uuid, mirroring lg's `@root`:
    top-level order is the root's child list. -/
def rootUuid : String := "@root"

def insertEdit (after : Option String) (xnode : Node) (cs : List Node) : List Node :=
  match after with
  | none => xnode :: cs
  | some a => if hasUuid a cs then insertAfterUuid a xnode cs else cs ++ [xnode]

/-- insert: fresh block under parent, positioned after sibling `after`
    (none = first child; missing sibling anchor = last). -/
def Doc.insert (d : Doc) (parent : String) (after : Option String) (uuid content : String) : Doc :=
  let xnode := ⟨uuid, content, []⟩
  if parent = rootUuid then ⟨insertEdit after xnode d.roots⟩
  else ⟨mapChildrenOfL parent (insertEdit after xnode) d.roots⟩

/-- delete: remove the subtree rooted at uuid u. -/
def Doc.delete (d : Doc) (u : String) : Doc :=
  ⟨deepMapList (hasUuid u) (removeUuid u) d.roots⟩

/-- move: swap u with its previous/next sibling. -/
def Doc.move (d : Doc) (u : String) (up : Bool) : Doc :=
  ⟨deepMapList (hasUuid u) (swapUuid u up) d.roots⟩

/-- indent: make u the last child of its previous sibling. -/
def Doc.indent (d : Doc) (u : String) : Doc :=
  ⟨deepMapList (hasUuid u) (indentEdit u) d.roots⟩

/-- outdent: move u to become the sibling right after its parent. -/
def Doc.outdent (d : Doc) (u : String) : Doc :=
  ⟨deepMapList (hasParentOf u) (outdentEdit u) d.roots⟩

/-- save: replace the content of uuid u. -/
def saveEdit (u content : String) : List Node → List Node
  | [] => []
  | ⟨nu, nc, cs⟩ :: ns =>
    if nu = u then ⟨nu, content, cs⟩ :: ns
    else ⟨nu, nc, cs⟩ :: saveEdit u content ns

def Doc.save (d : Doc) (u content : String) : Doc :=
  ⟨deepMapList (hasUuid u) (saveEdit u content) d.roots⟩

/-! ## the state machine -/

/-- Closed event type — every state transition is one of these.
    Fresh uuids are event parameters supplied by the environment;
    the transition function itself is pure and total. -/
inductive Op where
  | insert (parent : String) (after : Option String) (uuid content : String)
  | delete (u : String)
  | move (u : String) (up : Bool)
  | indent (u : String)
  | outdent (u : String)
  | save (u content : String)
  deriving Repr

def Doc.step (d : Doc) : Op → Doc
  | .insert parent after uuid content => d.insert parent after uuid content
  | .delete u => d.delete u
  | .move u up => d.move u up
  | .indent u => d.indent u
  | .outdent u => d.outdent u
  | .save u content => d.save u content

/-- Fold a trace of events. -/
def Doc.run (d : Doc) (ops : List Op) : Doc :=
  ops.foldl Doc.step d

/-- Empty document. -/
def Doc.empty : Doc := ⟨[]⟩

/-! ## lookup -/

mutual
def Node.lookup (u : String) : Node → Option String
  | ⟨u', c, cs⟩ =>
    if u' = u then some c
    else lookupList u cs

def lookupList (u : String) : List Node → Option String
  | [] => none
  | n :: ns => (Node.lookup u n) <|> lookupList u ns
end

def Doc.lookup (u : String) (d : Doc) : Option String :=
  lookupList u d.roots

end Outliner
