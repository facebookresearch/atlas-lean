/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.SizeOfATest

/-!
# How large should a test before a choice be: examples

* Two independent standard Gaussian coordinates on the plane: the mean of
  `sign(x + y) x` is `1/√π`, and the gain of a test with two users per version and `s = 1` is
  the formula of the gain.
* `r = 100` and `N = 1000`: the best size is `100`, its gain is `800 c √(1/2)`, a test of `50`
  users per version gains less, and the bounds on the loss hold.
* A test on half of the users per version, `n = N/2`, gains nothing; a test on a quarter of the
  users per version keeps at most half of the gain of knowing the difference.
-/

namespace CSLibExtTest.MachineLearning.Bandit.SizeOfATest

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
open scoped NNReal

-- The product of two standard Gaussian laws on the plane.
private noncomputable def P₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

-- The product law is a probability measure.
private instance : IsProbabilityMeasure P₂ := by
  unfold P₂
  infer_instance

-- The first coordinate has the standard Gaussian law.
private theorem hasLaw_fst : HasLaw Prod.fst (gaussianReal 0 1) P₂ :=
  ⟨measurable_fst.aemeasurable, by simp [P₂]⟩

-- The second coordinate has the standard Gaussian law.
private theorem hasLaw_snd : HasLaw Prod.snd (gaussianReal 0 1) P₂ :=
  ⟨measurable_snd.aemeasurable, by simp [P₂]⟩

-- The two coordinates are independent.
private theorem indep : IndepFun Prod.fst Prod.snd P₂ := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable, hasLaw_fst.map_eq, hasLaw_snd.map_eq]
  simp [P₂]

/-! ### The mean of `sign(Δ + Z) Δ` -/

-- For two independent standard Gaussian variables, the mean of `sign(x + y) x` is `1/√π`.
example : ∫ ω, Real.sign (ω.1 + ω.2) * ω.1 ∂P₂ = 1 / Real.sqrt Real.pi := by
  rw [integral_sign_add_mul_eq hasLaw_fst hasLaw_snd indep]
  have hpi := Real.pi_pos
  rw [show ((1 : ℝ≥0) : ℝ) + ((1 : ℝ≥0) : ℝ) = 2 by norm_num, NNReal.coe_one, mul_one,
    Real.sqrt_div' _ hpi.le]
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 hpi
  field_simp

-- With `σ = 1`, `s = 1` and two users per version the noise is standard, and the gain of the test
-- is `(1/√(2π)) (N - 4) √(2/(2 + 2))`.
example (N : ℝ) : (N - 2 * 2) / 2 * ∫ ω, Real.sign (ω.1 + ω.2) * ω.1 ∂P₂ =
    testGain (1 / Real.sqrt (2 * Real.pi)) 2 N 2 := by
  have h1 : HasLaw Prod.fst (gaussianReal 0 ((1 : ℝ) ^ 2).toNNReal) P₂ := by
    simpa using hasLaw_fst
  have h2 : HasLaw Prod.snd (gaussianReal 0 (2 * (1 : ℝ) ^ 2 / 2).toNNReal) P₂ := by
    simpa using hasLaw_snd
  have h := (testGain_eq_integral (N := N) zero_le_one two_pos h1 h2 indep).1
  rw [h]
  norm_num

/-! ### The best size -/

-- For `r = 100` and `N = 1000`, the best size is `100`.
example : bestTestSize 100 1000 = 100 := bestTestSize_examples.1

-- Its gain is `800 c √(1/2)`.
example (c : ℝ) : testGain c 100 1000 (bestTestSize 100 1000) = 800 * c * Real.sqrt (1 / 2) := by
  rw [bestTestSize_examples.1, testGain]
  norm_num
  ring

-- A test with `50` users per version gains less.
example : testGain 1 100 1000 50 < testGain 1 100 1000 100 := by
  have h := (bestTestSize_spec (r := 100) (N := 1000) (by norm_num) (by norm_num)).2.2.2.2.1 1
    one_pos 50 (by norm_num) (by rw [bestTestSize_examples.1]; norm_num)
  rwa [bestTestSize_examples.1] at h

-- The best test keeps at least `1000 - 2 √(10⁵)` for `c = 1`.
example : 1 * 1000 - 2 * 1 * Real.sqrt (100 * 1000) ≤ testGain 1 100 1000 100 := by
  have h := (testGain_loss (c := 1) (r := 100) (N := 1000) zero_le_one (by norm_num)
    (by norm_num)).1
  rwa [bestTestSize_examples.1] at h

/-! ### Fixed shares -/

-- Testing half of the users per version gains nothing.
example (c r N : ℝ) : testGain c r N (N / 2) = 0 := by
  simp only [testGain]
  ring_nf

-- A test on a quarter of the users per version keeps at most half of the gain `cN`.
example (c r N : ℝ) (hc : 0 ≤ c) (hr : 0 < r) (hN : 0 < N) :
    testGain c r N ((1 / 2) * N / 2) ≤ c * N - (1 / 2) * c * N :=
  (testGain_loss hc hr hN).2 (1 / 2) (by norm_num) (by norm_num)

end CSLibExtTest.MachineLearning.Bandit.SizeOfATest
