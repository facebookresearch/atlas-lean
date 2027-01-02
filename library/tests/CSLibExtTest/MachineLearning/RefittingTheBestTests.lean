/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.RefittingTheBest

/-!
# Refitting a Gaussian law to the best samples: examples

* The best half, `z = 0`: the exact values of `I`, `v` and the bounds `2` and `2.02`.
* One round on the real line with the standard Gaussian law: the identity, and `1 + 2x` (mean `1`,
  standard deviation `2`).
* The refitting at the rounds `t = 0` and `t = 1`, and from a point mass (`σ₀ = 0`).
* Nothing added to the variance (`s = 0`): the variances and the steps tend to `0`; with `s = 1`,
  started at the limit variance, the means tend to infinity.
-/

namespace CSLibExtTest.MachineLearning.RefittingTheBest

open MeasureTheory ProbabilityTheory Filter Topology Cslib.MachineLearning
open MathlibExt.Probability.Causality.MissingData (inverseMillsRatio)

/-! ### The best half -/

-- For `z = 0`, `I = √(2/π)`.
example : inverseMillsRatio 0 = Real.sqrt (2 / Real.pi) := refit_selected_half.1

-- For `z = 0`, `v = 1 - 2/π`.
example : selectedVariance 0 = 1 - 2 / Real.pi := refit_selected_half.2.1

-- For `z = 0`, the coefficient `I/(1 - √v)` lies between `2` and `2.02`.
example : 2 < inverseMillsRatio 0 / (1 - Real.sqrt (selectedVariance 0)) ∧
    inverseMillsRatio 0 / (1 - Real.sqrt (selectedVariance 0)) < 2.02 :=
  refit_selected_half.2.2

/-! ### One round -/

-- The identity on the real line has the standard Gaussian law.
private theorem hasLaw_id : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ((1 : ℝ) ^ 2).toNNReal)
    (gaussianReal 0 1) :=
  ⟨measurable_id.aemeasurable, by simp⟩

-- The part of the standard Gaussian law at or above `z` has mean `I` and variance `v`.
example (z : ℝ) :
    ∫ x, id x ∂(gaussianReal 0 1)[|{x | 0 + 1 * z ≤ id x}] = 0 + 1 * inverseMillsRatio (-z) ∧
    ∫ x, (id x - (0 + 1 * inverseMillsRatio (-z))) ^ 2
      ∂(gaussianReal 0 1)[|{x | 0 + 1 * z ≤ id x}] = 1 ^ 2 * selectedVariance z :=
  ⟨(gaussian_selected_moments zero_le_one hasLaw_id measurable_id z).1,
    (gaussian_selected_moments zero_le_one hasLaw_id measurable_id z).2.1⟩

-- The variable `1 + 2x` has the law `N(1, 4)`.
private theorem hasLaw_affine : HasLaw (fun x : ℝ ↦ 1 + 2 * x)
    (gaussianReal 1 ((2 : ℝ) ^ 2).toNNReal) (gaussianReal 0 1) := by
  refine ⟨(measurable_const.add (measurable_const.mul measurable_id)).aemeasurable, ?_⟩
  rw [show (fun x : ℝ ↦ 1 + 2 * x) = (fun x ↦ 1 + x) ∘ (fun x ↦ 2 * x) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  congr 1
  · ring
  · ext
    simp

-- For `1 + 2x` the part at or above `1 + 2z` has mean `1 + 2I` and variance `4v`.
example (z : ℝ) :
    ∫ x, (1 + 2 * x) ∂(gaussianReal 0 1)[|{x | 1 + 2 * z ≤ 1 + 2 * x}] =
      1 + 2 * inverseMillsRatio (-z) ∧
    ∫ x, (1 + 2 * x - (1 + 2 * inverseMillsRatio (-z))) ^ 2
      ∂(gaussianReal 0 1)[|{x | 1 + 2 * z ≤ 1 + 2 * x}] = 2 ^ 2 * selectedVariance z := by
  have h := gaussian_selected_moments (by norm_num) hasLaw_affine
    (measurable_const.add (measurable_const.mul measurable_id)) z
  exact ⟨h.1, h.2.1⟩

-- The kept variance lies strictly between `0` and `1`.
example (z : ℝ) : 0 < selectedVariance z ∧ selectedVariance z < 1 :=
  (gaussian_selected_moments zero_le_one hasLaw_id measurable_id z).2.2

/-! ### The refitting stops -/

-- The standard deviations `σ_t = √v ^ t`, from `σ₀ = 1`.
private noncomputable def sd (z : ℝ) (t : ℕ) : ℝ := Real.sqrt (selectedVariance z) ^ t

-- The means `μ_t = Σ_{k < t} σ_k I`, from `μ₀ = 0`.
private noncomputable def mean (z : ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range t, sd z k * inverseMillsRatio (-z)

-- The means follow the refitting.
private theorem mean_succ (z : ℝ) (t : ℕ) :
    mean z (t + 1) = mean z t + sd z t * inverseMillsRatio (-z) :=
  Finset.sum_range_succ _ _

-- The standard deviations follow the refitting.
private theorem sd_succ (z : ℝ) (t : ℕ) :
    sd z (t + 1) = Real.sqrt (selectedVariance z) * sd z t := by
  simp only [sd, pow_succ]
  ring

-- The closed forms at the rounds `0` and `1`.
example (z : ℝ) :
    sd z 0 = sd z 0 * Real.sqrt (selectedVariance z) ^ 0 ∧
    sd z 1 = sd z 0 * Real.sqrt (selectedVariance z) ^ 1 ∧
    mean z 0 = mean z 0 + sd z 0 * inverseMillsRatio (-z) *
      (1 - Real.sqrt (selectedVariance z) ^ 0) / (1 - Real.sqrt (selectedVariance z)) ∧
    mean z 1 = mean z 0 + sd z 0 * inverseMillsRatio (-z) *
      (1 - Real.sqrt (selectedVariance z) ^ 1) / (1 - Real.sqrt (selectedVariance z)) := by
  have h := refit_selected_converges z (mean z) (sd z) (mean_succ z) (sd_succ z)
  exact ⟨h.1 0, h.1 1, h.2.1 0, h.2.1 1⟩

-- From `σ₀ = 1` the means never decrease and never exceed `I/(1 - √v)`.
example (z : ℝ) : Monotone (mean z) ∧
    ∀ t, mean z t ≤ inverseMillsRatio (-z) / (1 - Real.sqrt (selectedVariance z)) := by
  have h := (refit_selected_converges z (mean z) (sd z) (mean_succ z) (sd_succ z)).2.2.1
    (by simp [sd])
  simpa [mean, sd] using h

-- From a point mass, `σ₀ = 0`, the mean does not move.
example (z c : ℝ) : Tendsto (fun _ : ℕ ↦ c) atTop
    (𝓝 ((fun _ : ℕ ↦ c) 0 + (fun _ : ℕ ↦ (0 : ℝ)) 0 * inverseMillsRatio (-z) /
      (1 - Real.sqrt (selectedVariance z)))) :=
  (refit_selected_converges z (fun _ ↦ c) (fun _ ↦ 0) (fun t ↦ by simp) (fun t ↦ by simp)).2.2.2

/-! ### A floor of noise -/

-- For `s = 0`, from the variance `0`: the variances and the steps tend to `0`.
example (z c : ℝ) : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop
    (𝓝 ((0 : ℝ) ^ 2 / (1 - selectedVariance z))) ∧
    Tendsto (fun t : ℕ ↦ (fun _ : ℕ ↦ c) (t + 1) - (fun _ : ℕ ↦ c) t) atTop
      (𝓝 (Real.sqrt ((0 : ℝ) ^ 2 / (1 - selectedVariance z)) * inverseMillsRatio (-z))) := by
  have h := refit_selected_with_noise z 0 (fun _ ↦ c) (fun _ ↦ 0) (fun t ↦ by simp)
    (fun t ↦ by simp)
  exact ⟨h.1, h.2.1⟩

-- For `s = 1`, started at the limit variance `1/(1 - v)`, the means tend to infinity.
example (z c : ℝ) : Tendsto (fun t : ℕ ↦ c + t * (Real.sqrt (1 / (1 - selectedVariance z)) *
    inverseMillsRatio (-z))) atTop atTop := by
  have hv := (gaussian_selected_moments zero_le_one hasLaw_id measurable_id z).2.2
  have hw : ∀ t : ℕ, (fun _ : ℕ ↦ 1 / (1 - selectedVariance z)) (t + 1) =
      selectedVariance z * (fun _ : ℕ ↦ 1 / (1 - selectedVariance z)) t + 1 ^ 2 := by
    intro t
    have : 1 - selectedVariance z ≠ 0 := by linarith
    field_simp
    ring
  refine (refit_selected_with_noise z 1 (fun t : ℕ ↦ c + t * (Real.sqrt
    (1 / (1 - selectedVariance z)) * inverseMillsRatio (-z)))
    (fun _ : ℕ ↦ 1 / (1 - selectedVariance z)) hw (fun t ↦ ?_)).2.2 one_ne_zero
  push_cast
  ring

end CSLibExtTest.MachineLearning.RefittingTheBest
