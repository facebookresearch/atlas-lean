/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LurothBorelBernstein
import MathlibExt.NumberTheory.LurothConsecutiveDigitsVolumeLurothCylinder
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Filter MeasureTheory MetaMathlibExt
open scoped ENNReal

-- Exponential thresholds give a null set, even though the initial threshold is one.
example :
    volume {x ∈ Set.Ioc (0 : ℝ) 1 | ∃ᶠ n in atTop, (2 : ℝ) ^ n ≤ lurothDigitSeq x n} = 0 := by
  apply (volume_lurothDigit_ge_zero_one (fun n => (2 : ℝ) ^ n) (fun _ => by positivity)).1
  simpa [one_div, inv_pow] using summable_geometric_two

-- A threshold below one tests the full-measure case where reciprocal thresholds exceed one.
example :
    volume {x ∈ Set.Ioc (0 : ℝ) 1 | ∃ᶠ n in atTop, (1 / 2 : ℝ) ≤ lurothDigitSeq x n} = 1 := by
  apply (volume_lurothDigit_ge_zero_one (fun _ => (1 / 2 : ℝ)) (fun _ => by positivity)).2
  simp [summable_const_iff]

-- Linear growth is already slow enough for the threshold to be met infinitely often a.e.
example :
    volume {x ∈ Set.Ioc (0 : ℝ) 1 |
      ∃ᶠ (n : ℕ) in atTop, (n : ℝ) + 1 ≤ lurothDigitSeq x n} = 1 := by
  apply (volume_lurothDigit_ge_zero_one (fun n => (n : ℝ) + 1) (fun _ => by positivity)).2
  simpa using mt (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)⁻¹) 1).1
    Real.not_summable_natCast_inv

-- The one-digit cylinder (2) has volume 1/2; this uses the cylinder law, not the zero-one law.
example : volume {x ∈ Set.Ioc (0 : ℝ) 1 | lurothDigitSeq x 0 = 2} = 1 / 2 := by
  have h := volume_lurothCylinder (n := 1) (fun _ => 2)
  norm_num [Fin.forall_fin_one, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] at h ⊢
  exact h

-- A constant function never reaches a strictly larger threshold.
example : volume {x ∈ Set.Ioc (0 : ℝ) 1 |
    ∃ᶠ n in atTop, (1 : ℝ) ≤ (fun _ : Fin 2 → ℕ => (0 : ℝ))
      (fun i => lurothDigitSeq x (n + i))} = 0 := by
  simp [show ¬ (1 : ℝ) ≤ 0 by norm_num]

-- Equality with the threshold is allowed, so a constant equal threshold gives full measure.
example : volume {x ∈ Set.Ioc (0 : ℝ) 1 |
    ∃ᶠ n in atTop, (0 : ℝ) ≤ (fun _ : Fin 2 → ℕ => (0 : ℝ))
      (fun i => lurothDigitSeq x (n + i))} = 1 := by
  have hf : ∃ᶠ _n in (atTop : Filter ℕ), (0 : ℝ) ≤ 0 := Frequently.of_forall fun _ => le_rfl
  rw [show {x ∈ Set.Ioc (0 : ℝ) 1 | ∃ᶠ _n in (atTop : Filter ℕ), (0 : ℝ) ≤ 0} = Set.Ioc 0 1 by
    ext x
    simp only [Set.mem_ofPred_eq, hf, and_true]]
  simp

-- At block length zero there is just one tuple, of mass one by the empty product convention.
example : volume {x ∈ Set.Ioc (0 : ℝ) 1 |
    ∃ᶠ n in atTop, (0 : ℝ) ≤ (fun _ : Fin 0 → ℕ => (0 : ℝ))
      (fun i => lurothDigitSeq x (n + i))} = 1 := by
  apply (volume_lurothConsecutiveDigits_zero_one (m := 0) (fun _ => 0) (fun _ => 0)).2
  simp
