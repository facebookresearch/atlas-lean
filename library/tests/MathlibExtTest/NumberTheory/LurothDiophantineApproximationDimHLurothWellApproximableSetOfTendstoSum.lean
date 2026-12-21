/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LurothDiophantineApproximationDimHLurothWellApproximableSetOfTendstoSum
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The inverse-square Lüroth approximation function

The critical sum is a positive multiple of the harmonic sum.
-/

namespace MetaMathlibExt

open Filter MeasureTheory
open scoped ENNReal

private noncomputable def inverseSquare (q : ℕ) : ℝ :=
  if q = 0 then 1 else ((q : ℝ) ^ (2 : ℝ))⁻¹

private lemma square_eq {q : ℕ} (hq : 1 ≤ q) :
    inverseSquare q = ((q : ℝ) ^ (2 : ℝ))⁻¹ := by
  simp [inverseSquare, show q ≠ 0 by omega]

private lemma square_log {q : ℕ} (hq : 1 ≤ q) :
    Real.log (inverseSquare q) = -(2 * Real.log q) := by
  rw [square_eq hq, Real.log_inv, Real.log_rpow (Nat.cast_pos.mpr hq)]

private lemma square_pos (q : ℕ) : 0 < inverseSquare q := by
  by_cases h : q = 0
  · simp [h, inverseSquare]
  rw [square_eq (by omega)]
  positivity

example : dimH (lurothWellApproximableSet inverseSquare) = (3 : ℝ≥0∞)⁻¹ := by
  have ho : lowerOrderAtInfinity inverseSquare = 2 := by
    have h : inverseSquare =ᶠ[atTop] fun q : ℕ => ((q : ℝ) ^ (2 : ℝ))⁻¹ :=
      (eventually_ge_atTop 1).mono fun _ hq => square_eq hq
    have he : lowerOrderAtInfinity inverseSquare =
        lowerOrderAtInfinity (fun q => ((q : ℝ) ^ (2 : ℝ))⁻¹) := by
      apply liminf_congr
      filter_upwards [h] with q hq
      rw [hq]
    rw [he, lowerOrderAtInfinity_rpow_inv]
    norm_num
  have h1 (q : ℕ) : inverseSquare q ≤ 1 := by
    by_cases h : q = 0
    · simp [h, inverseSquare]
    have hq : 1 ≤ q := by omega
    rw [square_eq hq]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hq) (by norm_num))
  rw [dimH_lurothWellApproximableSet_of_tendsto_sum inverseSquare square_pos h1
    (by rw [ho]; norm_num) (1 / 3) (by rw [ho]; norm_num)]
  · rw [ho]
    norm_num
  · have he (q : ℕ) (hq : 1 ≤ q) :
        (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (q : ℝ) ^ (1 - 1 / 3 : ℝ) *
          inverseSquare q ^ (1 / 3 : ℝ) = (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      have hp := square_pos q
      apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_rpow hq0, Real.log_rpow hp, square_log hq]
      ring
    intro q hq Q hQ _
    dsimp only
    rw [he q hq, he Q hQ]
  · have hl : 0 < Real.log 2 / 3 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
    apply (Real.tendsto_sum_range_one_div_nat_succ_atTop.atTop_mul_const hl).congr'
    refine .of_forall fun N => ?_
    dsimp only
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun i _ => i + 1) (by simp) (by simp)
      (fun q hq => ⟨q - 1, by simp at hq ⊢; omega, by simp at hq; omega⟩) ?_
    intro i _
    have hi : 1 ≤ i + 1 := by omega
    have hi0 : (0 : ℝ) < ↑(i + 1 : ℕ) := Nat.cast_pos.mpr hi
    have hp := square_pos (i + 1)
    have hr : (inverseSquare (i + 1) / ↑(i + 1 : ℕ)) ^ (1 / 3 : ℝ) =
        1 / ↑(i + 1 : ℕ) := by
      apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
      rw [Real.log_rpow (by positivity), Real.log_div hp.ne' hi0.ne', square_log hi,
        Real.log_div one_ne_zero hi0.ne', Real.log_one]
      ring
    rw [hr, Real.log_div hp.ne' (by norm_num), square_log hi]
    push_cast
    ring

end MetaMathlibExt
