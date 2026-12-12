/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.PathCoverSingletons
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FinCases

@[expose] public section

namespace MathlibExtTest.Combinatorics.Digraph.PathCoverSingletons

open MathlibExt.Combinatorics.Digraph.PathCoverWanted _root_.Digraph

/-- **Maximum-weight matchings exist.** For every digraph on a finite vertex set, some matching
of `B^ε` has the largest weight among all matchings, so for every finite transitive DAG the
hypotheses of `Digraph.minPathCover_of_maxWeightMatching` can be met. -/
private theorem exists_maxWeightMatching {V : Type*} [Fintype V] (D : Digraph V) :
    ∃ M : D.doubleCoverWithSelfEdges.Subgraph, M.IsMatching ∧
      ∀ M' : D.doubleCoverWithSelfEdges.Subgraph, M'.IsMatching →
        matchingWeight M' ≤ matchingWeight M := by
  classical
  have : Fintype D.doubleCoverWithSelfEdges.Subgraph := Fintype.ofFinite _
  have hbot : (⊥ : D.doubleCoverWithSelfEdges.Subgraph).IsMatching := fun v hv => by
    simp at hv
  obtain ⟨M, hM, hmax⟩ := (Finset.univ.filter fun M : D.doubleCoverWithSelfEdges.Subgraph =>
    M.IsMatching).exists_max_image matchingWeight ⟨⊥, by simpa using hbot⟩
  refine ⟨M, (Finset.mem_filter.mp hM).2, fun M' hM' => hmax M' ?_⟩
  simpa using hM'

/-- The transitive DAG on `Fin 4` with the arcs `0 → 1`, `1 → 2`, `0 → 2` and `3 → 2`. -/
private abbrev fourDAG : Digraph (Fin 4) :=
  ⟨fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 0 ∧ y = 2) ∨ (x = 3 ∧ y = 2)⟩

private theorem fourDAG_trans : IsTransitiveDAG fourDAG :=
  ⟨by decide, by decide⟩

/-- `{{0, 1, 2}, {3}}` covers `fourDAG` with two paths, one of them a single vertex. -/
private theorem coverA : IsPathCover fourDAG {{0, 1, 2}, {3}} := by
  have h₁ : IsPath fourDAG ({0, 1, 2} : Finset (Fin 4)) := by
    refine ⟨[0, 1, 2], by decide, by decide, by decide, ?_⟩
    ext a
    simp
  have h₂ : IsPath fourDAG ({3} : Finset (Fin 4)) := by
    refine ⟨[3], by decide, by decide, by decide, ?_⟩
    ext a
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact ⟨h₁, ⟨0, by decide⟩⟩
    · exact ⟨h₂, ⟨3, by decide⟩⟩
  · intro s hs t ht hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> first | exact absurd rfl hne | decide
  · intro a
    fin_cases a
    · exact ⟨{0, 1, 2}, by simp, by decide⟩
    · exact ⟨{0, 1, 2}, by simp, by decide⟩
    · exact ⟨{0, 1, 2}, by simp, by decide⟩
    · exact ⟨{3}, by simp, by decide⟩

/-- `{{0, 1}, {3, 2}}` covers `fourDAG` with two paths, none of them a single vertex. -/
private theorem coverB : IsPathCover fourDAG {{0, 1}, {3, 2}} := by
  have h₁ : IsPath fourDAG ({0, 1} : Finset (Fin 4)) := by
    refine ⟨[0, 1], by decide, by decide, by decide, ?_⟩
    ext a
    simp
  have h₂ : IsPath fourDAG ({3, 2} : Finset (Fin 4)) := by
    refine ⟨[3, 2], by decide, by decide, by decide, ?_⟩
    ext a
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact ⟨h₁, ⟨0, by decide⟩⟩
    · exact ⟨h₂, ⟨3, by decide⟩⟩
  · intro s hs t ht hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> first | exact absurd rfl hne | decide
  · intro a
    fin_cases a
    · exact ⟨{0, 1}, by simp, by decide⟩
    · exact ⟨{0, 1}, by simp, by decide⟩
    · exact ⟨{3, 2}, by simp, by decide⟩
    · exact ⟨{3, 2}, by simp, by decide⟩

/-- `fourDAG` needs two paths: `0` and `3` are joined by no arc. -/
private theorem minPathCoverSize_fourDAG : minPathCoverSize fourDAG = 2 := by
  have hub := minPathCoverSize_le_card fourDAG coverA
  have hcard : ({{0, 1, 2}, {3}} : Finset (Finset (Fin 4))).card = 2 := by decide
  have hlb : 2 ≤ minPathCoverSize fourDAG := by
    rw [minPathCover_eq_maxAntichain fourDAG fourDAG_trans]
    have hanti : @IsAntichain (Fin 4) (toPartialOrder fourDAG fourDAG_trans).le
        ↑({0, 3} : Finset (Fin 4)) := by
      intro x hx y hy hne hle
      rw [Finset.coe_insert, Finset.coe_singleton] at hx hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rw [toPartialOrder_le] at hle
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hne | revert hle; decide
    have h2 := @MathlibExt.Combinatorics.Order.DilworthWanted.card_le_maxAntichainSize
      (Fin 4) inferInstance (toPartialOrder fourDAG fourDAG_trans) ({0, 3} : Finset (Fin 4)) hanti
    have hcard : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
    change 2 ≤ @MathlibExt.Combinatorics.Order.DilworthWanted.maxAntichainSize (Fin 4)
      inferInstance (toPartialOrder fourDAG fourDAG_trans)
    omega
  omega

/-- **Minimality alone does not isolate a vertex.** `{{0, 1}, {3, 2}}` is a minimum path cover of
`fourDAG` with no single-vertex path. -/
example : IsPathCover fourDAG {{0, 1}, {3, 2}} ∧
    ({{0, 1}, {3, 2}} : Finset (Finset (Fin 4))).card = minPathCoverSize fourDAG ∧
    (({{0, 1}, {3, 2}} : Finset (Finset (Fin 4))).filter fun s => s.card = 1).card = 0 :=
  ⟨coverB, by rw [minPathCoverSize_fourDAG]; decide, by decide⟩

/-- **The light self-edges isolate a vertex.** For every maximum-weight matching `M` of `B^ε` for
`fourDAG`, the contracted components form a path cover with `minPathCoverSize fourDAG = 2` paths,
at least one of which is a single vertex, since the minimum path cover `{{0, 1, 2}, {3}}` has
one. -/
example (M : fourDAG.doubleCoverWithSelfEdges.Subgraph) (hM : M.IsMatching)
    (hmax : ∀ M' : fourDAG.doubleCoverWithSelfEdges.Subgraph, M'.IsMatching →
      matchingWeight M' ≤ matchingWeight M) :
    IsPathCover fourDAG (contractedComponents M) ∧ (contractedComponents M).card = 2 ∧
      1 ≤ ((contractedComponents M).filter fun s => s.card = 1).card := by
  obtain ⟨hC, hcard, hsingle⟩ := minPathCover_of_maxWeightMatching fourDAG_trans hM hmax
  have hA := hsingle _ coverA (by rw [minPathCoverSize_fourDAG]; decide)
  have hA1 :
      (({{0, 1, 2}, {3}} : Finset (Finset (Fin 4))).filter fun s => s.card = 1).card = 1 := by
    decide
  exact ⟨hC, hcard.trans minPathCoverSize_fourDAG, hA1 ▸ hA⟩

/-- **Non-vacuity.** `fourDAG` has a maximum-weight matching, so the previous example applies. -/
example : ∃ M : fourDAG.doubleCoverWithSelfEdges.Subgraph, M.IsMatching ∧
    ∀ M' : fourDAG.doubleCoverWithSelfEdges.Subgraph, M'.IsMatching →
      matchingWeight M' ≤ matchingWeight M :=
  exists_maxWeightMatching fourDAG

end MathlibExtTest.Combinatorics.Digraph.PathCoverSingletons
