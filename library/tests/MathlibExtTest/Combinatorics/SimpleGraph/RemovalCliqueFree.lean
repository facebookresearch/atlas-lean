/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.SimpleGraph.Sum
import MathlibExt.Combinatorics.SimpleGraph.RemovalCliqueFree

/-!
# Tests for clique removal in graphs with a forbidden subgraph
-/

namespace SimpleGraph

private def triangleAndEdge : SimpleGraph (Fin 3 ⊕ Fin 2) :=
  (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 2))

private def paddedTriangle (n : ℕ) : SimpleGraph (Fin 3 ⊕ ULift.{1} (Fin n)) :=
  (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (ULift.{1} (Fin n)))

private lemma triangleAndEdge_free (n : ℕ) : triangleAndEdge.Free (paddedTriangle n) := by
  classical
  rintro ⟨f⟩
  have neighbor (x : Fin 3 ⊕ Fin 2) : ∃ y, triangleAndEdge.Adj x y := by
    rcases x with x | x
    · obtain ⟨y, hy⟩ := exists_ne x
      exact ⟨.inl y, sum_adj_inl.mpr hy.symm⟩
    · obtain ⟨y, hy⟩ := exists_ne x
      exact ⟨.inr y, sum_adj_inr.mpr hy.symm⟩
  have inTriangle (x : Fin 3 ⊕ Fin 2) : ∃ i, f x = Sum.inl i := by
    obtain ⟨y, hxy⟩ := neighbor x
    have h : (paddedTriangle n).Adj (f x) (f y) := f.toHom.map_adj hxy
    rcases hx : f x with i | i
    · exact ⟨i, rfl⟩
    · rw [hx] at h
      cases hy : f y <;> rw [hy] at h <;> cases h
  have hcard := Fintype.card_le_of_injective (fun x ↦ (inTriangle x).choose)
    (fun x y h ↦ f.injective (by
      change f x = f y
      change (inTriangle x).choose = (inTriangle y).choose at h
      rw [(inTriangle x).choose_spec, (inTriangle y).choose_spec, h]))
  simp at hcard

private lemma paddedTriangle_not_cliqueFree (n : ℕ) : ¬(paddedTriangle n).CliqueFree 3 :=
  IsContained.not_cliqueFree ⟨Embedding.sumInl.toCopy⟩

-- Apply the theorem to a triangle padded with enough isolated vertices to reach its threshold.
-- The forbidden graph has chromatic number three, and a proper subgraph is necessary.
private theorem removes_edges_from_paddedTriangle :
    ∃ n : ℕ, ∃ F < paddedTriangle n, F.CliqueFree 3 ∧
      ((Nat.card (paddedTriangle n).edgeSet : ℝ) - Nat.card F.edgeSet) ≤
        (1 / 10 : ℝ) * (Fintype.card (Fin 3 ⊕ ULift.{1} (Fin n)) : ℝ) ^ 2 := by
  have hχ : triangleAndEdge.chromaticNumber = (2 : ℕ∞) + 1 := by
    rw [triangleAndEdge, chromaticNumber_sum, chromaticNumber_top, chromaticNumber_top]
    norm_num
    decide
  obtain ⟨N, hN⟩ := exists_cliqueFree_subgraph_of_free triangleAndEdge hχ
    (ε := 1 / 10) (by norm_num)
  have hcard : N ≤ Fintype.card (Fin 3 ⊕ ULift.{1} (Fin N)) := by simp
  obtain ⟨F, hle, hfree, hbound⟩ :=
    hN _ hcard _ (triangleAndEdge_free N)
  have hne : F ≠ paddedTriangle N := fun h ↦ paddedTriangle_not_cliqueFree N (h ▸ hfree)
  exact ⟨N, F, lt_of_le_of_ne hle hne, hfree, hbound⟩

-- The unpadded H-free triangle has a budget of 9/10 at ε = 1/10.
-- Every triangle-free spanning subgraph requires at least one edge deletion.
private theorem one_tenth_budget_fails_for_triangle :
    triangleAndEdge.Free (paddedTriangle 0) ∧
      ¬∃ F ≤ paddedTriangle 0, F.CliqueFree 3 ∧
        ((Nat.card (paddedTriangle 0).edgeSet : ℝ) - Nat.card F.edgeSet) ≤
          (1 / 10 : ℝ) * (Fintype.card (Fin 3 ⊕ ULift.{1} (Fin 0)) : ℝ) ^ 2 := by
  classical
  refine ⟨triangleAndEdge_free 0, ?_⟩
  rintro ⟨F, hle, hfree, hbound⟩
  have hne : F ≠ paddedTriangle 0 := fun h ↦ paddedTriangle_not_cliqueFree 0 (h ▸ hfree)
  have hlt := Finset.card_lt_card (edgeFinset_ssubset_edgeFinset.mpr (lt_of_le_of_ne hle hne))
  rw [← card_edgeSet, ← card_edgeSet, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at hlt
  have hone : (Nat.card F.edgeSet + 1 : ℝ) ≤ Nat.card (paddedTriangle 0).edgeSet := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  have hneed : (1 : ℝ) ≤ Nat.card (paddedTriangle 0).edgeSet - Nat.card F.edgeSet :=
    (le_sub_iff_add_le).2 (by simpa only [add_comm] using hone)
  have hsize : Fintype.card (Fin 3 ⊕ ULift.{1} (Fin 0)) = 3 := by simp
  have hbudget : (1 / 10 : ℝ) * (Fintype.card (Fin 3 ⊕ ULift.{1} (Fin 0)) : ℝ) ^ 2 < 1 := by
    rw [hsize, div_mul_eq_mul_div₀, one_mul, div_lt_iff₀ (by norm_num : (0 : ℝ) < 10),
      one_mul, pow_two]
    exact_mod_cast (show (3 * 3 : ℕ) < 10 by decide)
  exact hbudget.not_ge (hneed.trans hbound)

-- A zero budget cannot work at any size for the same H-free family.
private theorem zero_budget_fails_for_paddedTriangle (n : ℕ) :
    ¬∃ F ≤ paddedTriangle n, F.CliqueFree 3 ∧
      ((Nat.card (paddedTriangle n).edgeSet : ℝ) - Nat.card F.edgeSet) ≤
        (0 : ℝ) * (Fintype.card (Fin 3 ⊕ ULift.{1} (Fin n)) : ℝ) ^ 2 := by
  classical
  rintro ⟨F, hle, hfree, hbound⟩
  have hne : F ≠ paddedTriangle n := fun h ↦ paddedTriangle_not_cliqueFree n (h ▸ hfree)
  have hlt := Finset.card_lt_card (edgeFinset_ssubset_edgeFinset.mpr (lt_of_le_of_ne hle hne))
  rw [← card_edgeSet, ← card_edgeSet, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at hlt
  have hpos : (Nat.card F.edgeSet : ℝ) < Nat.card (paddedTriangle n).edgeSet := by
    exact_mod_cast hlt
  simpa using hbound.not_gt (by simpa using sub_pos.mpr hpos)

end SimpleGraph
