/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Choosing intervals with small total weight of heavily intersected marks

Suppose finitely many rows each have `L > 0` candidate windows, all pairwise disjoint across
and within rows. Given finitely many nonempty sets of marked coordinates with nonnegative
weights, one can select a window per row so that marks with at least half their coordinates
in the selected union have total weight at most `2 / L` times the total weight of all marks.

## References

* [M. Talagrand, *Maharam's problem* (§3, (3.17)–(3.21); §5, (5.8))][talagrand2006maharam]
-/

@[expose] public section

open Finset
open scoped NNReal

namespace MathlibExt.MeasureTheory.Talagrand

private theorem choose_minima {ι : Type*} [Fintype ι] {L : ℕ} (hL : 0 < L)
    (score : ι × Fin L → ℝ≥0) : ∃ f : ι → Fin L,
    L * (∑ i, score (i, f i)) ≤ ∑ ij, score ij := by
  classical
  choose f hf hmin using fun i ↦ univ.exists_min_image (fun j ↦ score (i, j))
    (show (univ : Finset (Fin L)).Nonempty from ⟨⟨0, hL⟩, mem_univ _⟩)
  refine ⟨f, ?_⟩
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  simpa [nsmul_eq_mul] using sum_le_sum (s := univ) (fun j _ ↦ hmin i j (mem_univ _))

private theorem sum_inter_card_le {α ι : Type*} [DecidableEq α] [Fintype ι]
    (I : Finset α) (W : ι → Finset α) (hW : Pairwise fun i j ↦ Disjoint (W i) (W j)) :
    ∑ i, (I ∩ W i).card ≤ I.card := by
  have hd : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint (fun i ↦ I ∩ W i) :=
    fun _ _ _ _ hij ↦ (hW hij).mono inter_subset_right inter_subset_right
  rw [← card_biUnion hd, ← inter_biUnion]
  exact card_le_card inter_subset_left

/-- From each row of `L` candidate windows select one. The marks with half or more of their
coordinates in the selected union have weight at most `2/L` times the total weight. -/
theorem choose_sparse_windows {α ι η : Type*} [DecidableEq α] [Fintype ι] [Fintype η]
    {L : ℕ} (hL : 0 < L) (W : ι × Fin L → Finset α)
    (hd : Pairwise fun p q ↦ Disjoint (W p) (W q)) (I : η → Finset α)
    (hne : ∀ m, (I m).Nonempty) (w : η → ℝ≥0) : ∃ f : ι → Fin L,
    let U := univ.biUnion fun i ↦ W (i, f i)
    L * (∑ m ∈ univ.filter (fun m ↦ (I m).card ≤ 2 * (I m ∩ U).card), w m) ≤ 2 * ∑ m, w m := by
  classical
  let unit (m : η) : ℝ≥0 := w m / (I m).card
  let score (p : ι × Fin L) := ∑ m, unit m * (I m ∩ W p).card
  have hunit (m : η) : unit m * (I m).card = w m :=
    div_mul_cancel₀ _ (by exact_mod_cast card_ne_zero.mpr (hne m))
  have htotal : ∑ p, score p ≤ ∑ m, w m := by
    unfold score
    rw [sum_comm]
    apply sum_le_sum
    intro m _
    rw [← mul_sum, ← hunit m]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast sum_inter_card_le (I m) W hd) zero_le
  obtain ⟨f, hf⟩ := choose_minima hL score
  refine ⟨f, ?_⟩
  let U := univ.biUnion fun i ↦ W (i, f i)
  let heavy := univ.filter (fun m ↦ (I m).card ≤ 2 * (I m ∩ U).card)
  have hfrac (m : η) (hm : m ∈ heavy) : w m ≤ 2 * ∑ i, unit m * (I m ∩ W (i, f i)).card := by
    rw [← hunit m, ← mul_sum, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ zero_le
    have hcard : (I m ∩ U).card ≤ ∑ i, (I m ∩ W (i, f i)).card := by
      rw [show I m ∩ U = univ.biUnion (fun i ↦ I m ∩ W (i, f i)) from inter_biUnion _ _ _]
      exact card_biUnion_le
    exact_mod_cast (mem_filter.mp hm).2.trans (Nat.mul_le_mul_left 2 hcard)
  have hheavy : (∑ m ∈ heavy, w m) ≤ 2 * ∑ i, score (i, f i) := calc
    _ ≤ ∑ m ∈ heavy, 2 * ∑ i, unit m * (I m ∩ W (i, f i)).card := sum_le_sum hfrac
    _ ≤ ∑ m, 2 * ∑ i, unit m * (I m ∩ W (i, f i)).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ zero_le)
    _ = _ := by rw [← mul_sum, sum_comm]
  calc (L : ℝ≥0) * (∑ m ∈ heavy, w m) ≤ L * (2 * ∑ i, score (i, f i)) := by gcongr
       _ = 2 * (L * ∑ i, score (i, f i)) := mul_left_comm _ _ _
       _ ≤ _ := by gcongr; exact hf.trans htotal

end MathlibExt.MeasureTheory.Talagrand
