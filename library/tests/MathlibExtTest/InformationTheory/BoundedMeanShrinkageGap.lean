/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BoundedMeanShrinkageGap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped BigOperators ENNReal

example :
    let U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let P := Measure.pi fun _ : Fin 4 => U
    let T := fun x : Fin 4 → ℝ =>
      (2 / 3 : ℝ) * ((∑ i, x i) / 4) + 1 / 6
    (∫ x, (T x - 1 / 2) ^ 2 ∂P) = 1 / 108 := by
  classical
  intro U P T
  let _ : IsProbabilityMeasure U :=
    ⟨by
      change volume.restrict (Icc (0 : ℝ) 1) univ = 1
      rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hs : ∀ᵐ x ∂U, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have moment (k : ℕ) :
      (∫ x : ℝ, x ^ k ∂U) =
        ((1 : ℝ) ^ (k + 1) - (0 : ℝ) ^ (k + 1)) / ((k : ℝ) + 1) := by
    change (∫ x in Icc (0 : ℝ) 1, x ^ k) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
  have hm : (∫ x : ℝ, x ∂U) = 1 / 2 := by
    have h := moment 1
    norm_num at h
    exact h
  have he2 : (∫ x : ℝ, x ^ 2 ∂U) = 1 / 3 := by
    have h := moment 2
    norm_num at h
    exact h
  have h1 : Integrable (fun x : ℝ => x) U := continuous_id.integrableOn_Icc
  have h2 : Integrable (fun x : ℝ => x ^ 2) U :=
    (continuous_id.pow 2).integrableOn_Icc
  have hD : (∫ x : ℝ, x * (1 - x) ∂U) = 1 / 6 := by
    rw [show (fun x : ℝ => x * (1 - x)) = (fun x => x - x ^ 2) by funext x; ring,
      integral_sub h1 h2, hm, he2]
    norm_num
  have h := (InformationTheory.bounded_mean_shrinkage_gap (n := 4) (by decide) U hs).1
  change
    (∫ x : Fin 4 → ℝ,
      ((Real.sqrt 4 / (1 + Real.sqrt 4)) * ((∑ i, x i) / 4) +
        (1 / 2 : ℝ) / (1 + Real.sqrt 4) - (∫ y : ℝ, y ∂U)) ^ 2 ∂P) =
      (1 / 4 - (∫ y : ℝ, y * (1 - y) ∂U)) / (1 + Real.sqrt 4) ^ 2 at h
  have sq : Real.sqrt 4 = 2 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [hm, hD, sq] at h
  norm_num [T] at h ⊢
  exact h
