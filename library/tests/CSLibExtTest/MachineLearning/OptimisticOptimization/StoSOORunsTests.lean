/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.StoSOORuns
public import CSLibExtTest.MachineLearning.OptimisticOptimization.HierarchicalPartitionTests

/-!
# Tests for the existence of the runs of StoSOO

* On the dyadic partition of `[0, 1)`, the center of the node `(h, i)` is `(2 i + 1) / 2 ^ (h + 1)`,
  so the centers of `(0, 0)`, `(1, 0)` and `(1, 1)` are `1/2`, `1/4` and `3/4`, and `m_H ≥ 3`
  for every `H ≥ 1`.
* With `k = 8`, `H = 2`, the budget `n = 20 ≤ 8 · 3` and every `δ ∈ (0, 1)`, StoSOO has a run on
  the dyadic partition for every rule to break ties and every reward sequence; so does the
  smallest budget `n = k + 1 = 9` with `H = 1`.
* For the lexicographic rule and constant rewards, the run is unique.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOORuns

open Finset unitInterval Cslib.MachineLearning.OptimisticOptimization
open Cslib.MachineLearning.OptimisticOptimization.StoSOO

/-- On the dyadic partition, the center of the node `(h, i)` is `(2 i + 1) / 2 ^ (h + 1)`. -/
public theorem coe_point (h : ℕ) (i : Fin (2 ^ h)) :
    ((point dyadic ⟨h, i⟩ : Set.Ico (0 : ℝ) 1) : ℝ) = (2 * (i : ℕ) + 1) / 2 ^ (h + 1) := by
  have h2 := two_pow_mul_dyadicCenter h i
  show ((dyadic.center h i : Set.Ico (0 : ℝ) 1) : ℝ) = _
  rw [dyadic_center, eq_div_iff (by positivity), pow_succ]
  linear_combination 2 * h2

/-- On the dyadic partition, the centers `1/2`, `1/4` and `3/4` of the nodes `(0, 0)`, `(1, 0)`
and `(1, 1)` are distinct, so at least three centers have depth at most `H` for every `H ≥ 1`. -/
theorem three_le_card_centersUpTo {H : ℕ} (hH : 1 ≤ H) : 3 ≤ (centersUpTo dyadic H).card := by
  classical
  set a₀ : Node 2 := ⟨0, ⟨0, by norm_num⟩⟩
  set a₁ : Node 2 := ⟨1, ⟨0, by norm_num⟩⟩
  set a₂ : Node 2 := ⟨1, ⟨1, by norm_num⟩⟩
  have hsub : ({point dyadic a₀, point dyadic a₁, point dyadic a₂} : Finset _) ⊆
      centersUpTo dyadic H := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact point_mem_centersUpTo (Nat.zero_le H)
    · exact point_mem_centersUpTo hH
    · exact point_mem_centersUpTo hH
  have h01 : point dyadic a₀ ≠ point dyadic a₁ := fun h ↦ by
    have := congrArg Subtype.val h
    rw [coe_point, coe_point] at this
    norm_num at this
  have h02 : point dyadic a₀ ≠ point dyadic a₂ := fun h ↦ by
    have := congrArg Subtype.val h
    rw [coe_point, coe_point] at this
    norm_num at this
  have h12 : point dyadic a₁ ≠ point dyadic a₂ := fun h ↦ by
    have := congrArg Subtype.val h
    rw [coe_point, coe_point] at this
    norm_num at this
  have hcard : ({point dyadic a₀, point dyadic a₁, point dyadic a₂} : Finset _).card = 3 := by
    rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
  exact hcard ▸ card_le_card hsub

/-- With `k = 8`, `H = 2` and the budget `n = 20 ≤ 8 · 3`, StoSOO has a run on the dyadic
partition, for every rule, rewards and `δ ∈ (0, 1)`. -/
example (τ : TieRule 2) (y : ℕ → I) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ acts x, IsRun dyadic 8 2 20 δ τ y acts x :=
  exists_isRun τ y (by norm_num) (by norm_num)
    (by have := three_le_card_centersUpTo (H := 2) (by norm_num); omega) hδ0 hδ1

/-- The smallest budget `n = k + 1 = 9`, with `k = 8` and `H = 1`. -/
example (τ : TieRule 2) (y : ℕ → I) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ acts x, IsRun dyadic 8 1 9 δ τ y acts x :=
  exists_isRun τ y (by norm_num) le_rfl
    (by have := three_le_card_centersUpTo (H := 1) le_rfl; omega) hδ0 hδ1

/-- For the lexicographic rule and the rewards `0`, with `δ = 1/2`, StoSOO has exactly one run. -/
example : ∃! p : List (Action 2) × Set.Ico (0 : ℝ) 1,
    IsRun dyadic 8 2 20 (1 / 2) (TieRule.lex 2) (fun _ ↦ 0) p.1 p.2 := by
  obtain ⟨acts, x, h⟩ := exists_isRun (P := dyadic) (k := 8) (H := 2) (TieRule.lex 2)
    (fun _ ↦ (0 : I)) (n := 20) (δ := 1 / 2) (by norm_num) (by norm_num)
    (by have := three_le_card_centersUpTo (H := 2) (by norm_num); omega) (by norm_num)
    (by norm_num)
  refine ⟨(acts, x), h, fun p hp ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hp.unique h
  exact Prod.ext h1 h2

#print axioms Cslib.MachineLearning.OptimisticOptimization.StoSOO.exists_isRun

end CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOORuns
