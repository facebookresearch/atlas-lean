/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ContinuousBoxWinningCriterion
import Mathlib.Tactic

/-! # Tests for the continuous Box winning criterion -/

open Finset MathlibExt.GameTheory.ContinuousBox

private noncomputable def sizes (x : ℝ) : ℕ → ℝ
  | 0 => 11 / 10
  | 1 => 39 / 20
  | 2 => 41 / 20 + x
  | _ => 20

-- Only the three-smallest prefix works at x = 0. Its smallest capacity is below H₂,
-- so the positive-part truncation matters. Increasing the third size makes all prefixes fail.
example {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : Wins 1 (range 4) (sizes x) ↔ x = 0 := by
  have hsort : MonotoneOn (sizes x) (range 4 : Set ℕ) := by
    intro i hi j hj hij
    have hi' := mem_range.mp hi; have hj' := mem_range.mp hj
    interval_cases i <;> interval_cases j <;> norm_num [sizes] at * <;> linarith
  rw [maker_wins_iff_harmonic_prefix (by norm_num : (0 : ℝ) < 1) _ _ hsort]
  constructor
  · rintro ⟨t, ht, ht', h⟩
    interval_cases t <;> norm_num [sizes, sum_range_succ, harmonic_succ, harmonic_zero] at h <;>
      grind
  · rintro rfl
    refine ⟨3, by decide, by decide, ?_⟩
    norm_num [sizes, sum_range_succ, harmonic_succ, harmonic_zero]

-- Check the allocation semantics directly. Splitting a 2/3 budget as 1/6 and 1/2 leaves
-- exactly 2/3 in both boxes. Either deletion then permits a win on the following move.
example : Wins (2 / 3) (univ : Finset Bool) (fun b => if b then 5 / 6 else 7 / 6) := by
  let d (b : Bool) : ℝ := if b then 1 / 6 else 1 / 2
  rw [Wins.eq_1]
  refine ⟨univ_nonempty, d, ?_, ?_, Or.inr ?_⟩
  · intro i _; cases i <;> norm_num [d]
  · norm_num [Fintype.sum_bool, d]
  · intro i hi
    change Wins (2 / 3) (univ.erase i) ((fun b : Bool => if b then 5 / 6 else 7 / 6) - d)
    rw [Wins.eq_1]
    have hmem : (!i) ∈ (univ : Finset Bool).erase i := by cases i <;> decide
    refine ⟨⟨!i, hmem⟩, (fun _ => 2 / 3), fun _ _ => by norm_num, ?_, Or.inl ⟨!i, hmem, ?_⟩⟩
    · simp
    · cases i <;> norm_num [d, Pi.sub_apply]
