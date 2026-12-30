/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Numbering
import Mathlib.Data.List.Nodup

/-!
# Enumerating the links and their pieces

List east and north links separately, once per starting coordinate.
Each link contributes distinct unordered edges, and its unordered
endpoint marks recover the link, so no two lists overlap.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

/-- The unordered pair of labels of an edge. -/
def unordered (d : Label × Label) := s(d.1,d.2)

/-- The local pieces contain no loops. -/
theorem piece_ne (e : Link) (k : ℕ) : ∀ d ∈ pieces e k, d.1 ≠ d.2 := by
  unfold pieces
  split_ifs <;> simp [baseLabel,post,(LinkMark.tip_ne e).symm]

/-- Different positions in the local list give different unordered pairs. -/
theorem piece_nodup (e : Link) (k : ℕ) : ((pieces e k).map unordered).Nodup := by
  unfold pieces
  split_ifs <;> simp [unordered,baseLabel,post]

private theorem marks (e : Link) (k : ℕ) : ∀ d ∈ pieces e k, LinkMark e (unordered d) := by
  have last (i : Fin 8) : LinkMark e s(post e i, baseLabel (tip e)) := by
    rw [Sym2.eq_swap]
    exact .lead _ _
  unfold pieces
  split_ifs <;> simp [unordered, LinkMark.localPair, LinkMark.lead, LinkMark.direct, last]

namespace Mesh

/-- All the positive links of a mesh in a fixed order. -/
def linkList (m : Mesh) :=
  (((List.range m.w).product (List.range (m.h + 1))).map fun p => (p,false)) ++
  (((List.range (m.w + 1)).product (List.range m.h)).map fun p => (p,true))

/-- Concatenate all the link lists of local pieces. -/
def edgeList (m : Mesh) (k : Link → ℕ) :=
  m.linkList.flatMap (fun e => pieces e (k e))

variable {m : Mesh} {k : Link → ℕ}

/-- The link enumeration has the same members as the mesh link set. -/
theorem mem_linkList {e : Link} : e ∈ m.linkList ↔ e ∈ m.links := by
  rcases e with ⟨⟨x,y⟩, _ | _⟩ <;> simp [linkList,links]

/-- The list of all positive mesh links has no repetitions. -/
theorem linkList_nodup (m : Mesh) : m.linkList.Nodup := by
  rw [linkList, List.nodup_append]
  refine ⟨(List.nodup_range.product List.nodup_range).map ?_,
    (List.nodup_range.product List.nodup_range).map ?_, ?_⟩
  · exact fun _ _ h => congrArg Prod.fst h
  · exact fun _ _ h => congrArg Prod.fst h
  · simp

/-- A listed pair is exactly a piece of some link in the mesh. -/
theorem mem_edgeList {d : Label × Label} :
    d ∈ m.edgeList k ↔ ∃ e ∈ m.links, d ∈ pieces e (k e) := by
  simp only [edgeList,List.mem_flatMap,mem_linkList]

/-- The whole piece list has no repeated unordered pair. -/
theorem edgeList_nodup (m : Mesh) (k : Link → ℕ) :
    ((m.edgeList k).map unordered).Nodup := by
  rw [edgeList, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun e _ => piece_nodup _ _, m.linkList_nodup.imp ?_⟩
  intro e f h
  apply List.disjoint_left.mpr
  intro z hz hw
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hz
  obtain ⟨d',hd',he⟩ := List.mem_map.mp hw
  exact h ((marks e (k e) d hd).unique (he ▸ marks f (k f) d' hd'))

end Mesh

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
