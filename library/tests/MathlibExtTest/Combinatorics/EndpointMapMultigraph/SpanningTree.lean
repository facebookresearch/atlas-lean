/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.SpanningTree
public import Mathlib.Combinatorics.SimpleGraph.Star

@[expose] public section

namespace EndpointMapMultigraphSpanningTreeTest

open EndpointMapMultigraph SimpleGraph

/-! ### Two parallel edges and a loop

Edges `0` and `1` both join the vertices `0` and `1`, and edge `2` is a loop at `0`. -/

/-- First endpoints of the parallel pair and the loop. -/
abbrev p₁ : Fin 3 → Fin 2 := ![0, 0, 0]
/-- Second endpoints of the parallel pair and the loop. -/
abbrev p₂ : Fin 3 → Fin 2 := ![1, 1, 0]

/-- With no edges, the two vertices are not connected. -/
theorem not_isSpanningTree_empty : ¬IsSpanningTree p₁ p₂ ∅ := by
  intro h
  have hbot : underlyingGraph (fun e : (∅ : Finset (Fin 3)) => p₁ e)
      (fun e : (∅ : Finset (Fin 3)) => p₂ e) = ⊥ := by
    ext u v
    simp [underlyingGraph_adj]
  have h01 := h.1.preconnected 0 1
  rw [hbot, reachable_bot] at h01
  exact absurd h01 (by decide)

/-- One edge of a parallel pair is a spanning tree. -/
theorem isSpanningTree_singleton (e : Fin 3) (he : e ≠ 2) : IsSpanningTree p₁ p₂ {e} := by
  refine ⟨?_, ?_, by simp⟩
  · have hstar : underlyingGraph (fun f : ({e} : Finset (Fin 3)) => p₁ f)
        (fun f : ({e} : Finset (Fin 3)) => p₂ f) = starGraph 0 := by
      ext u v
      rw [underlyingGraph_adj, starGraph_adj]
      fin_cases e <;> fin_cases u <;> fin_cases v <;> simp_all
    rw [hstar]
    exact isTree_starGraph 0
  · fin_cases e <;> simp_all

/-- Both edges of the parallel pair together are no spanning tree. -/
theorem not_isSpanningTree_pair : ¬IsSpanningTree p₁ p₂ {0, 1} := by
  intro h
  have h01 : (0 : Fin 3) = 1 :=
    h.2.2 (show (0 : Fin 3) ∈ (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) by simp)
      (show (1 : Fin 3) ∈ (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) by simp) rfl
  exact absurd h01 (by decide)

/-- No spanning tree contains the loop. -/
theorem not_isSpanningTree_of_loop {t : Finset (Fin 3)} (ht : 2 ∈ t) :
    ¬IsSpanningTree p₁ p₂ t := fun h => h.2.1 2 ht rfl

/-- The spanning trees are the two single edges of the parallel pair. -/
theorem spanningTrees_parallel : spanningTrees p₁ p₂ = {{0}, {1}} := by
  ext t
  simp only [mem_spanningTrees, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have h2 : 2 ∉ t := fun h2 => not_isSpanningTree_of_loop h2 h
    have h01 : ¬(0 ∈ t ∧ 1 ∈ t) := fun h01 =>
      absurd (h.2.2 (Finset.mem_coe.2 h01.1) (Finset.mem_coe.2 h01.2) rfl) (by decide)
    have hcases : ∀ s : Finset (Fin 3), 2 ∉ s → ¬(0 ∈ s ∧ 1 ∈ s) →
        s = ∅ ∨ s = {0} ∨ s = {1} := by decide
    rcases hcases t h2 h01 with rfl | rfl | rfl
    · exact absurd h not_isSpanningTree_empty
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact isSpanningTree_singleton 0 (by decide)
    · exact isSpanningTree_singleton 1 (by decide)

/-! ### One vertex with a loop -/

/-- On a single vertex, the empty edge set is the only spanning tree, even with a loop there. -/
theorem spanningTrees_point :
    spanningTrees (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => 0) = {∅} := by
  ext t
  simp only [mem_spanningTrees, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hne
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hne
    exact h.2.1 e he rfl
  · rintro rfl
    exact ⟨IsTree.of_subsingleton, by simp, by simp⟩

/-! ### A triangle

Edges `0`, `1` and `2` join the vertices `0` and `1`, `1` and `2`, and `0` and `2`. -/

/-- First endpoints of the triangle. -/
abbrev k₁ : Fin 3 → Fin 3 := ![0, 1, 0]
/-- Second endpoints of the triangle. -/
abbrev k₂ : Fin 3 → Fin 3 := ![1, 2, 2]

/-- Two sides of the triangle form a spanning tree. -/
example : IsSpanningTree k₁ k₂ {0, 2} := by
  refine ⟨?_, by decide, ?_⟩
  · have hstar : underlyingGraph (fun f : ({0, 2} : Finset (Fin 3)) => k₁ f)
        (fun f : ({0, 2} : Finset (Fin 3)) => k₂ f) = starGraph 0 := by
      ext u v
      rw [underlyingGraph_adj, starGraph_adj]
      fin_cases u <;> fin_cases v <;> simp
    rw [hstar]
    exact isTree_starGraph 0
  · intro e he f hf hef
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he hf
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> simp_all

/-- All three sides of the triangle contain a cycle, so they form no spanning tree. -/
example : ¬IsSpanningTree k₁ k₂ Finset.univ := by
  intro h
  have htop : underlyingGraph (fun f : (Finset.univ : Finset (Fin 3)) => k₁ f)
      (fun f : (Finset.univ : Finset (Fin 3)) => k₂ f) = ⊤ := by
    ext u v
    rw [underlyingGraph_adj, top_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hcard := (htop ▸ h.1).card_edgeFinset
  rw [card_edgeFinset_top_eq_card_choose_two] at hcard
  simp at hcard

/-- A connected multigraph with finitely many edges has a spanning tree. -/
example : ∃ t, IsSpanningTree k₁ k₂ t := by
  refine exists_isSpanningTree ⟨fun u v => ?_⟩
  have h01 := (underlyingGraph_adj_of_ne k₁ k₂ (e := 0) (by decide)).reachable
  have h12 := (underlyingGraph_adj_of_ne k₁ k₂ (e := 1) (by decide)).reachable
  fin_cases u <;> fin_cases v
  all_goals first
    | exact Reachable.refl _
    | exact h01 | exact h12 | exact h01.symm | exact h12.symm
    | exact h01.trans h12 | exact (h01.trans h12).symm

end EndpointMapMultigraphSpanningTreeTest
