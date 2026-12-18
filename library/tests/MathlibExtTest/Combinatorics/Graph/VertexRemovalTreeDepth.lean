/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.VertexRemovalTreeDepth
import Mathlib.Tactic.FinCases

@[expose] public section

namespace MathlibExtTest.Combinatorics.Graph.VertexRemovalTreeDepth

open MathlibExt.Combinatorics.Graph

-- If every edge of `F` contains the vertex `w`, then `F` has tree-depth at most two: removing `w`
-- leaves no edge.
private theorem hasVertexRemovalTreeDepthAtMost_two_of_forall_mem {W : Type} (F : Set (Sym2 W))
    (w : W) (h : ∀ e ∈ F, w ∈ e) : HasVertexRemovalTreeDepthAtMost F 2 := by
  refine (hasVertexRemovalTreeDepthAtMost_add_one_iff F 1).2 ⟨w, fun c => ?_⟩
  refine (hasVertexRemovalTreeDepthAtMost_one_iff _).2
    (Set.eq_empty_of_forall_notMem fun e he => ?_)
  revert he
  refine Sym2.inductionOn e fun a b he => ?_
  simp only [Set.mem_preimage, Sym2.map_mk] at he
  rcases Sym2.mem_iff.1 (h _ he) with hw | hw
  · exact a.1.2 hw.symm
  · exact b.1.2 hw.symm

-- If `F` has an edge `s(x, y)` with `x ≠ v` and `y ≠ v` (a loop when `x = y`), then after
-- removing `v` some connected component keeps an edge: the component of `x`.
private theorem not_forall_component_eq_empty {W : Type} (F : Set (Sym2 W)) {v x y : W}
    (hx : x ≠ v) (hy : y ≠ v) (hxy : s(x, y) ∈ F) :
    ¬ ∀ c : (SimpleGraph.fromEdgeSet
        (Sym2.map ((↑) : ({v}ᶜ : Set W) → W) ⁻¹' F)).ConnectedComponent,
      Sym2.map ((↑) : c.supp → ({v}ᶜ : Set W)) ⁻¹'
        (Sym2.map ((↑) : ({v}ᶜ : Set W) → W) ⁻¹' F) = ∅ := by
  intro h
  let x' : ({v}ᶜ : Set W) := ⟨x, hx⟩
  let y' : ({v}ᶜ : Set W) := ⟨y, hy⟩
  let c := (SimpleGraph.fromEdgeSet
    (Sym2.map ((↑) : ({v}ᶜ : Set W) → W) ⁻¹' F)).connectedComponentMk x'
  have hxc : x' ∈ c.supp := rfl
  have hyc : y' ∈ c.supp := by
    by_cases hxy' : x' = y'
    · rw [← hxy']
      exact hxc
    · refine (c.mem_supp_congr_adj ((SimpleGraph.fromEdgeSet_adj _).2 ⟨?_, hxy'⟩)).1 hxc
      simpa [x', y'] using hxy
  have hmem : s((⟨x', hxc⟩ : c.supp), ⟨y', hyc⟩) ∈ Sym2.map ((↑) : c.supp → ({v}ᶜ : Set W)) ⁻¹'
      (Sym2.map ((↑) : ({v}ᶜ : Set W) → W) ⁻¹' F) := by
    simpa [x', y'] using hxy
  rw [h c] at hmem
  exact hmem

/-! ### Edgeless graphs -/

-- Every graph with no edges has tree-depth at most one.
example (V : Type) : HasVertexRemovalTreeDepthAtMost (∅ : Set (Sym2 V)) 1 :=
  (hasVertexRemovalTreeDepthAtMost_one_iff _).2 rfl

-- An edgeless graph with at least one vertex also has tree-depth at most two.
example (V : Type) [Nonempty V] : HasVertexRemovalTreeDepthAtMost (∅ : Set (Sym2 V)) 2 :=
  hasVertexRemovalTreeDepthAtMost_two_of_forall_mem ∅ (Classical.arbitrary V) fun _ he => he.elim

-- The graph with no vertices has tree-depth at most one, but not at most two: the clause for
-- `k > 1` asks for a vertex to remove.
example : HasVertexRemovalTreeDepthAtMost (∅ : Set (Sym2 Empty)) 1 :=
  (hasVertexRemovalTreeDepthAtMost_one_iff _).2 rfl

example : ¬ HasVertexRemovalTreeDepthAtMost (∅ : Set (Sym2 Empty)) 2 := by
  intro h
  obtain ⟨v, -⟩ := (hasVertexRemovalTreeDepthAtMost_add_one_iff _ 1).1 h
  exact v.elim

/-! ### A single edge -/

-- The graph with one edge has tree-depth at most two (remove either end), but not at most one.
example : HasVertexRemovalTreeDepthAtMost ({s(0, 1)} : Set (Sym2 (Fin 2))) 2 :=
  hasVertexRemovalTreeDepthAtMost_two_of_forall_mem _ 0 fun e he => by
    rw [Set.mem_singleton_iff.1 he]
    exact Sym2.mem_mk_left 0 1

example : ¬ HasVertexRemovalTreeDepthAtMost ({s(0, 1)} : Set (Sym2 (Fin 2))) 1 := by
  rw [hasVertexRemovalTreeDepthAtMost_one_iff]
  exact Set.singleton_ne_empty _

/-! ### Loops -/

-- One vertex with a loop: the loop is an edge, so the graph does not have tree-depth at most one;
-- removing the vertex leaves no vertex, so it has tree-depth at most two.
example : ¬ HasVertexRemovalTreeDepthAtMost ({s((), ())} : Set (Sym2 Unit)) 1 := by
  rw [hasVertexRemovalTreeDepthAtMost_one_iff]
  exact Set.singleton_ne_empty _

example : HasVertexRemovalTreeDepthAtMost ({s((), ())} : Set (Sym2 Unit)) 2 :=
  hasVertexRemovalTreeDepthAtMost_two_of_forall_mem _ () fun e he => by
    rw [Set.mem_singleton_iff.1 he]
    exact Sym2.mem_mk_left () ()

-- A loop at `0` and the edge `12`. Removing `1` or `2` leaves the connected component `{0}` with
-- its loop, and removing `0` leaves the edge `12`, so the graph does not have tree-depth at most
-- two. Without the loop, removing `1` would leave two components without edges.
private def loopAndEdge : Set (Sym2 (Fin 3)) := {s(0, 0), s(1, 2)}

example : ¬ HasVertexRemovalTreeDepthAtMost loopAndEdge 2 := by
  intro h
  obtain ⟨v, hv⟩ := (hasVertexRemovalTreeDepthAtMost_add_one_iff _ 1).1 h
  simp only [hasVertexRemovalTreeDepthAtMost_one_iff] at hv
  fin_cases v
  · exact not_forall_component_eq_empty loopAndEdge (x := 1) (y := 2) (by decide) (by decide)
      (by simp [loopAndEdge]) hv
  · exact not_forall_component_eq_empty loopAndEdge (x := 0) (y := 0) (by decide) (by decide)
      (by simp [loopAndEdge]) hv
  · exact not_forall_component_eq_empty loopAndEdge (x := 0) (y := 0) (by decide) (by decide)
      (by simp [loopAndEdge]) hv

/-! ### Two disjoint edges -/

-- Two disjoint edges, `01` and `23`.
private def twoEdges : Set (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}

-- The only edge that avoids `0` is `23`.
private theorem twoEdges_eq_two_of_mem :
    ∀ a b : Fin 4, s(a, b) ∈ twoEdges → a ≠ 0 → b ≠ 0 → a = 2 ∨ b = 2 := by
  simp only [twoEdges, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
  decide

-- Each of the two edges has tree-depth at most two, in the usual sense as here, so the usual
-- tree-depth of the pair, the maximum over its two connected components, is two. With one vertex
-- removed from the whole graph, the pair does not have tree-depth at most two: every vertex
-- removed leaves the other edge in a connected component.
example : ¬ HasVertexRemovalTreeDepthAtMost twoEdges 2 := by
  intro h
  obtain ⟨v, hv⟩ := (hasVertexRemovalTreeDepthAtMost_add_one_iff _ 1).1 h
  simp only [hasVertexRemovalTreeDepthAtMost_one_iff] at hv
  fin_cases v
  · exact not_forall_component_eq_empty twoEdges (x := 2) (y := 3) (by decide) (by decide)
      (by simp [twoEdges]) hv
  · exact not_forall_component_eq_empty twoEdges (x := 2) (y := 3) (by decide) (by decide)
      (by simp [twoEdges]) hv
  · exact not_forall_component_eq_empty twoEdges (x := 0) (y := 1) (by decide) (by decide)
      (by simp [twoEdges]) hv
  · exact not_forall_component_eq_empty twoEdges (x := 0) (y := 1) (by decide) (by decide)
      (by simp [twoEdges]) hv

-- The pair has tree-depth at most three: removing `0` leaves the connected components `{1}` and
-- `{2, 3}`, each of tree-depth at most two.
example : HasVertexRemovalTreeDepthAtMost twoEdges 3 := by
  refine (hasVertexRemovalTreeDepthAtMost_add_one_iff _ 2).2 ⟨0, fun c => ?_⟩
  by_cases h2 : (⟨2, by decide⟩ : ({0}ᶜ : Set (Fin 4))) ∈ c.supp
  · -- The component of `2`: every edge in it contains `2`.
    refine hasVertexRemovalTreeDepthAtMost_two_of_forall_mem _ ⟨_, h2⟩ fun e he => ?_
    revert he
    refine Sym2.inductionOn e fun a b he => ?_
    simp only [Set.mem_preimage, Sym2.map_mk] at he
    rcases twoEdges_eq_two_of_mem _ _ he a.1.2 b.1.2 with ha | hb
    · exact Sym2.mem_iff.2 (Or.inl (Subtype.ext (Subtype.ext ha.symm)))
    · exact Sym2.mem_iff.2 (Or.inr (Subtype.ext (Subtype.ext hb.symm)))
  · -- Any other component has no edge, since every edge avoiding `0` contains `2`.
    obtain ⟨w, hw⟩ := c.nonempty_supp
    refine hasVertexRemovalTreeDepthAtMost_two_of_forall_mem _ ⟨w, hw⟩ fun e he => ?_
    exfalso
    revert he
    refine Sym2.inductionOn e fun a b he => ?_
    simp only [Set.mem_preimage, Sym2.map_mk] at he
    rcases twoEdges_eq_two_of_mem _ _ he a.1.2 b.1.2 with ha | hb
    · have hab : a.1 = ⟨2, by decide⟩ := Subtype.ext ha
      exact h2 (hab ▸ a.2)
    · have hbb : b.1 = ⟨2, by decide⟩ := Subtype.ext hb
      exact h2 (hbb ▸ b.2)

end MathlibExtTest.Combinatorics.Graph.VertexRemovalTreeDepth
