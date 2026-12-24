/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.IntervalTestTransfer
import Mathlib.Tactic

open MathlibExt.Complexity MeasureTheory Set
open scoped ENNReal

namespace MathlibExtTest.Complexity.IntervalTestTransfer

-- Two distinct atomic laws: half mass at `0` and half at `2`, against a unit atom at `1`.
private noncomputable abbrev μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
private noncomputable abbrev ν : Measure ℝ := Measure.dirac 1

private instance : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩

open scoped Classical in
private lemma μ_real {s : Set ℝ} (hs : MeasurableSet s) :
    μ.real s = (if (0:ℝ) ∈ s then 1/2 else 0) + (if (2:ℝ) ∈ s then 1/2 else 0) := by
  simp only [μ, measureReal_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ hs, Set.indicator, Pi.one_apply, smul_eq_mul]
  split_ifs <;> simp [ENNReal.inv_two_add_inv_two]
  norm_num

open scoped Classical in
private lemma ν_real {s : Set ℝ} (hs : MeasurableSet s) :
    ν.real s = if (1:ℝ) ∈ s then 1 else 0 := by
  simp only [ν, measureReal_def, Measure.dirac_apply' _ hs, Set.indicator, Pi.one_apply]
  split_ifs <;> simp

-- The uniform closed-CDF error is `1/2`, attained at `0`.
private lemma closed (x : ℝ) : |μ.real (Iic x) - ν.real (Iic x)| ≤ 1/2 := by
  rw [μ_real measurableSet_Iic, ν_real measurableSet_Iic]
  simp only [mem_Iic]
  split_ifs <;> norm_num [abs_le] <;> linarith

example : |μ.real (Iic 0) - ν.real (Iic 0)| = 1/2 := by
  rw [μ_real measurableSet_Iic, ν_real measurableSet_Iic]; norm_num

-- The consumer statement, with explicit result types for the rays and all four intervals.
example (x : ℝ) : |μ.real (Iio x) - ν.real (Iio x)| ≤ 1/2 ∧
    |μ.real (Ici x) - ν.real (Ici x)| ≤ 1/2 ∧ |μ.real (Ioi x) - ν.real (Ioi x)| ≤ 1/2 :=
  (interval_test_transfer μ ν (1/2) closed).1 x

example (a b : ℝ) (hab : a ≤ b) : |μ.real (Icc a b) - ν.real (Icc a b)| ≤ 2*(1/2) ∧
    |μ.real (Ico a b) - ν.real (Ico a b)| ≤ 2*(1/2) ∧
    |μ.real (Ioc a b) - ν.real (Ioc a b)| ≤ 2*(1/2) ∧
    |μ.real (Ioo a b) - ν.real (Ioo a b)| ≤ 2*(1/2) :=
  (interval_test_transfer μ ν (1/2) closed).2 a b hab

-- Exact errors that tell the endpoint conventions apart: `[0,1)` has error `1/2`, while
-- `(0,1]` has error `1`, and `(0,2)` attains the bound `2e = 1`.
example : |μ.real (Ico 0 1) - ν.real (Ico 0 1)| = 1/2 := by
  rw [μ_real measurableSet_Ico, ν_real measurableSet_Ico]; norm_num

example : |μ.real (Ioc 0 1) - ν.real (Ioc 0 1)| = 1 := by
  rw [μ_real measurableSet_Ioc, ν_real measurableSet_Ioc]; norm_num

example : |μ.real (Ioo 0 2) - ν.real (Ioo 0 2)| = 1 := by
  rw [μ_real measurableSet_Ioo, ν_real measurableSet_Ioo]; norm_num

-- At equal endpoints `1, 1` the closed interval has error `1`; the other three are empty.
example : |μ.real (Icc 1 1) - ν.real (Icc 1 1)| = 1 ∧
    |μ.real (Ico 1 1) - ν.real (Ico 1 1)| = 0 ∧ |μ.real (Ioc 1 1) - ν.real (Ioc 1 1)| = 0 ∧
    |μ.real (Ioo 1 1) - ν.real (Ioo 1 1)| = 0 := by
  rw [μ_real measurableSet_Icc, ν_real measurableSet_Icc]
  simp

end MathlibExtTest.Complexity.IntervalTestTransfer
