/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ImportanceTruncationError
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory
open scoped BigOperators

example :
    let μ := bernoulliMeasure true false (⟨1 / 4, by constructor <;> norm_num⟩ : unitInterval)
    let P := Measure.pi fun _ : Fin 57 => μ
    (∫ z, |(∑ i, if z i then -(3 / 4 : ℝ) else 1 / 3) / 57 - 1 / 16| ∂P) ≤
      5 / 12 := by
  classical
  intro μ P
  let q : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
  let ν := bernoulliMeasure true false q
  let f : Bool → ℝ := fun b => if b then -(1 / 4 : ℝ) else 1
  let r := fun b : Bool => ν.real {b} / μ.real {b}
  have mT : μ.real {true} = 1 / 4 := by simp [μ]
  have mF : μ.real {false} = 3 / 4 := by norm_num [μ]
  have nT : ν.real {true} = 3 / 4 := by simp [ν, q]
  have nF : ν.real {false} = 1 / 4 := by norm_num [ν, q]
  have ac : ν ≪ μ := by
    intro s h
    have he : s = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro b hb
      have hz : μ {b} = 0 := by
        apply le_antisymm _ zero_le
        simpa [h] using (measure_mono (Set.singleton_subset_iff.mpr hb) :
          μ {b} ≤ μ s)
      have hpos : 0 < μ.real {b} := by cases b <;> norm_num [mF, mT]
      simp [measureReal_def,hz] at hpos
    simp [he]
  have rt : r true = 3 := by norm_num [r, nT, mT]
  have rf : r false = 1 / 3 := by norm_num [r, nF, mF]
  have intBool (g : Bool → ℝ) :
      (∫ x, g x ∂ν) = (1 / 4) * g false + (3 / 4) * g true := by
    rw [integral_fintype Integrable.of_finite]
    change (∑ x : Bool, ν.real {x} * g x) = _
    simp [nT, nF, add_comm]
  have ef : (∫ x, f x ∂ν) = 1 / 16 := by rw [intBool]; norm_num [f]
  have ef2 : (∫ x, f x ^ 2 ∂ν) = 19 / 64 := by rw [intBool]; norm_num [f]
  have eTail : (∫ x, (if (1 / 3 : ℝ) < r x then |f x| else 0) ∂ν) = 3 / 16 := by
    rw [intBool]
    norm_num [rf, rt, f]
  have weighted (x : Bool) :
      r x * f x = if x then -(3 / 4 : ℝ) else 1 / 3 := by
    cases x <;> norm_num [rf, rt, f]
  have h := InformationTheory.importance_truncation_error μ ν ac f
    (n := 57) (by decide) (1 / 3) (by norm_num)
  change (∫ z, |(∑ i, r (z i) * f (z i)) / (57 : ℝ) - ∫ x, f x ∂ν| ∂P) ≤
    Real.sqrt ((1 / 3) * (∫ x, f x ^ 2 ∂ν) / 57) +
      2 * ∫ x, (if (1 / 3 : ℝ) < r x then |f x| else 0) ∂ν at h
  simp only [weighted, ef, ef2, eTail] at h
  have hs : Real.sqrt ((1 / 3 : ℝ) * (19 / 64) / 57) = 1 / 24 := by
    rw [show (1 / 3 : ℝ) * (19 / 64) / 57 = (1 / 24 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 24)]
  rw [hs] at h
  linarith only [h]
