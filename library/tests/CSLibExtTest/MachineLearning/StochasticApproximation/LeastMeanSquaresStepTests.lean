/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.StochasticApproximation.LeastMeanSquaresStep
import MathlibExt.Probability.BrownianMotion.BrownianMomentBound
import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.Probability.ContinuousDistributions
import Mathlib.Tactic.NormNum

/-!
# Tests for the largest step of the least-mean-squares rule

The two examples with Gaussian coordinates of variance $v$ assume $v > 0$, and the first also $d \ge
1$; every other hypothesis of the theorems is proved in these tests.

* Gaussian coordinates of variance $v > 0$: $\kappa = 3$, and in dimension $d \ge 1$ the factor $q$
  is below $1$ exactly when $0 < \eta v < 2/(d + 2)$; in dimension $1$ the bound is $2/3$.
* Dimension $1$, Gaussian inputs of variance $1$, no noise and $\eta = 7/10$: the mean error tends
  to $0$ while, from $e_0 = 1$, the mean squared error is $(107/100)^t$, which tends to $\infty$.
  The divergence in the module is stated for $s^2 > 0$; this test is the case $s^2 = 0$ with $q >
  1$.
* The same with $\eta = 2/3$: then $q = 1$, and without noise the mean squared error stays
  $|e_0|^2$.
* Gaussian inputs and Gaussian noise of variance $1$ in dimension $1$, with $\eta = 1/2$: the mean
  squared error tends to $1$.
* Random signs: $\kappa = 1$, and in dimension $3$ the factor $q$ is below $1$ exactly when $0 <
  \eta < 2/3$.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open Cslib.MachineLearning.StochasticApproximation.LeastMeanSquaresStep

/-! ### Gaussian inputs -/

-- A centred Gaussian has a finite fourth moment.
private lemma gaussian_four (v : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
  have h4 : MemLp id 4 (gaussianReal 0 v) := memLp_id_gaussianReal 4
  refine (h4.integrable_norm_pow (by norm_num)).congr (Eventually.of_forall fun x => ?_)
  simp only [id, Real.norm_eq_abs]
  rw [← abs_pow]
  exact abs_of_nonneg (by positivity)

-- A centred Gaussian has a finite second moment.
private lemma gaussian_two (v : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq

-- The second moment of a centred Gaussian is its variance.
private lemma gaussian_sq (v : ℝ≥0) : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
  simpa using MathlibExt.Probability.ContinuousDistributions.integral_sub_sq_gaussianReal 0 v

-- The mean of a centred Gaussian is $0$.
private lemma gaussian_mean (v : ℝ≥0) : ∫ x, x ∂(gaussianReal 0 v) = 0 :=
  integral_id_gaussianReal

-- With Gaussian coordinates, $\kappa = 3$: the factor $q$ is below $1$ exactly when $0 < \eta v <
-- 2/(d + 2)$.
example (d : ℕ) (hd : 0 < d) (v : ℝ≥0) (hv : 0 < (v : ℝ)) (s : ℝ≥0) (η : ℝ) :
    growthFactor d η v 3 < 1 ↔ 0 < η * v ∧ η * v * (d + 2) < 2 := by
  have h := ((second_moment (d := d) (ν := gaussianReal 0 v) (τ := gaussianReal 0 s)
    (κ := 3) (s2 := s) (gaussian_four v) (gaussian_mean v) (gaussian_sq v)
    (by rw [StatMech.SLE.integral_pow_four_gaussianReal]) (gaussian_two s) (gaussian_mean s)
    (gaussian_sq s) η 0).2.2.1 hd hv)
  rw [h]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

-- In dimension $1$ the bound for Gaussian coordinates is $2/3$.
example (v : ℝ≥0) (hv : 0 < (v : ℝ)) (η : ℝ) :
    growthFactor 1 η v 3 < 1 ↔ 0 < η * v ∧ η * v < 2 / 3 := by
  have h := ((second_moment (d := 1) (ν := gaussianReal 0 v) (τ := gaussianReal 0 v)
    (κ := 3) (s2 := v) (gaussian_four v) (gaussian_mean v) (gaussian_sq v)
    (by rw [StatMech.SLE.integral_pow_four_gaussianReal]) (gaussian_two v) (gaussian_mean v)
    (gaussian_sq v) η 0).2.2.1 one_pos hv)
  rw [h]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> push_cast at * <;> linarith

/-! ### Dimension one -/

-- No noise.
private noncomputable abbrev noNoise : Measure ℝ := Measure.dirac 0

-- The noise `noNoise` has a finite second moment.
private lemma noNoise_two : Integrable (fun v : ℝ => v ^ 2) noNoise :=
  integrable_dirac (by simp)

-- The start $e_0 = 1$ in dimension $1$.
private abbrev startOne : Fin 1 → ℝ := fun _ => 1

-- The mean error tends to $0$ with $\eta = 7/10$.
example : Tendsto (fun t => ∫ e, e 0 ∂(errorLaw (7 / 10) (gaussianReal 0 1) noNoise startOne t))
    atTop (𝓝 0) := by
  have h := (mean_error (d := 1) (gaussian_four 1) (gaussian_mean 1) (gaussian_sq 1)
    noNoise_two (by simp) (7 / 10)).2 one_pos (by norm_num)
  exact (h.2 (by norm_num)) startOne 0

-- The mean squared error is $(107/100)^t$ with $\eta = 7/10$ and no noise, and tends to $\infty$.
example : (∀ t, ∫ e, e ⬝ᵥ e ∂(errorLaw (7 / 10) (gaussianReal 0 1) noNoise startOne t) =
      (107 / 100) ^ t) ∧
    Tendsto (fun t => ∫ e, e ⬝ᵥ e ∂(errorLaw (7 / 10) (gaussianReal 0 1) noNoise startOne t))
      atTop atTop := by
  have hq : growthFactor 1 (7 / 10) ((1 : ℝ≥0) : ℝ) 3 = 107 / 100 := by
    norm_num [growthFactor]
  have h : ∀ t, ∫ e, e ⬝ᵥ e ∂(errorLaw (7 / 10) (gaussianReal 0 1) noNoise startOne t) =
      (107 / 100) ^ t := by
    intro t
    rw [(second_moment (d := 1) (κ := 3) (s2 := 0) (gaussian_four 1) (gaussian_mean 1)
      (gaussian_sq 1) (by rw [StatMech.SLE.integral_pow_four_gaussianReal])
      noNoise_two (by simp) (by simp) (7 / 10) startOne).1 t, hq]
    simp [dotProduct]
  refine ⟨h, ?_⟩
  simp only [h]
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

-- With $\eta = 2/3$, $q = 1$, and without noise the mean squared error stays $|e_0|^2 = 1$.
example (t : ℕ) :
    ∫ e, e ⬝ᵥ e ∂(errorLaw (2 / 3) (gaussianReal 0 1) noNoise startOne t) = 1 := by
  have hq : growthFactor 1 (2 / 3) ((1 : ℝ≥0) : ℝ) 3 = 1 := by
    norm_num [growthFactor]
  rw [(second_moment (d := 1) (κ := 3) (s2 := 0) (gaussian_four 1) (gaussian_mean 1)
    (gaussian_sq 1) (by rw [StatMech.SLE.integral_pow_four_gaussianReal])
    noNoise_two (by simp) (by simp) (2 / 3) startOne).1 t, hq]
  simp [dotProduct]

-- With Gaussian noise of variance $1$ and $\eta = 1/2$, the mean squared error tends to $1$.
example : Tendsto (fun t => ∫ e, e ⬝ᵥ e ∂(errorLaw (1 / 2) (gaussianReal 0 1)
    (gaussianReal 0 1) startOne t)) atTop (𝓝 1) := by
  have h := (second_moment (d := 1) (κ := 3) (s2 := ((1 : ℝ≥0) : ℝ)) (gaussian_four 1)
    (gaussian_mean 1) (gaussian_sq 1)
    (by rw [StatMech.SLE.integral_pow_four_gaussianReal]) (gaussian_two 1)
    (gaussian_mean 1) (gaussian_sq 1) (1 / 2) startOne).2.2.2.1 one_pos (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-! ### Random signs -/

-- Coordinates equal to $1$ or $-1$ with probability $1/2$ each.
private noncomputable abbrev signs : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac (-1))

-- The random signs form a probability law.
private instance isProbabilityMeasure_signs : IsProbabilityMeasure signs :=
  ⟨by simp [signs, ENNReal.inv_two_add_inv_two]⟩

-- An integral against the random signs.
private lemma integral_signs (f : ℝ → ℝ) : ∫ x, f x ∂signs = (f 1 + f (-1)) / 2 := by
  rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp
  ring

-- Every function is integrable against the random signs.
private lemma integrable_signs (f : ℝ → ℝ) : Integrable f signs :=
  ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure
    (by simp)

-- With random signs, $\kappa = 1$: in dimension $3$ the factor $q$ is below $1$ exactly when $0 <
-- \eta < 2/3$.
example (η : ℝ) : growthFactor 3 η 1 1 < 1 ↔ 0 < η ∧ η < 2 / 3 := by
  have h := ((second_moment (d := 3) (ν := signs) (τ := signs) (κ := 1) (s2 := 1)
    (integrable_signs _) (by rw [integral_signs]; norm_num) (by rw [integral_signs]; norm_num)
    (by rw [integral_signs]; norm_num) (integrable_signs _) (by rw [integral_signs]; norm_num)
    (by rw [integral_signs]; norm_num) η 0).2.2.1 (by norm_num) one_pos)
  rw [h]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by linarith, ?_⟩ <;> push_cast at * <;> linarith
