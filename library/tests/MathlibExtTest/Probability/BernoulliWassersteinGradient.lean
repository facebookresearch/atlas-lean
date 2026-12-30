/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.BernoulliWassersteinGradient

/-!
# Unbiased estimation of the Wasserstein gradient between two Bernoulli laws: tests

* The estimator `0` has bias exactly `1` at every `p ≠ θ`, so the bound `1` of the first theorem
  cannot be improved.
* The first theorem for one sample, the estimator `sign(1/2 - x)` (the gradient of the loss of
  the empirical law) and `c = 9/10`.
* The randomized estimator with `r = 2/5`: the expected number of samples is `3`; with
  `p = 1/4` and `θ = 1/2` its mean is `1`, its second moment is finite, and its variance is at
  least `(3/5) (5/2)^(n + 1) P(S_n ≠ 1)` for every `n`.
* The first theorem for an estimator whose section at one sample is not integrable.
-/

public section

namespace MathlibExtTest.Probability.BernoulliWassersteinGradient

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability.BernoulliWassersteinGradient
open scoped ENNReal

-- The estimator `0` has bias exactly `1` at every `p ≠ θ`.
example {m : ℕ} (p : unitInterval) {θ : ℝ} (hpθ : (p : ℝ) ≠ θ) :
    |∫ _z, (0 : ℝ) ∂((Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p).prod
      (Measure.dirac ())) - Real.sign (θ - p)| = 1 := by
  rw [integral_zero, zero_sub, abs_neg]
  rcases lt_or_gt_of_ne hpθ with h | h
  · rw [Real.sign_of_pos (by linarith), abs_one]
  · rw [Real.sign_of_neg (by linarith), abs_neg, abs_one]

-- One sample, the gradient of the loss of the empirical law, and `c = 9/10`.
example : ∃ p : unitInterval, (p : ℝ) ≠ 1 / 2 ∧
    9 / 10 < |∫ z, Real.sign (1 / 2 - if z.1 0 then 1 else 0)
      ∂((Measure.pi fun _ : Fin 1 ↦ bernoulliMeasure true false p).prod (Measure.dirac ())) -
      Real.sign (1 / 2 - p)| :=
  exists_lt_abs_integral_sub_sign (Measure.dirac ())
    (fun x _ ↦ Real.sign (1 / 2 - if x 0 then 1 else 0)) (by norm_num) (by norm_num) (by norm_num)

-- With `r = 2/5` the expected number of samples is `3`; with `p = 1/4` and `θ = 1/2` the mean of
-- the estimator is `1` and its second moment is finite.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (X : ℕ → Ω → ℝ)
    (hXm : ∀ i, Measurable (X i)) (hX01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hXp : ∀ i, P.real {ω | X i ω = 1} = 1 / 4) (hind : iIndepFun X P) (N : Ω → ℕ)
    (hNm : Measurable N) (hNlaw : ∀ n, P.real {ω | n ≤ N ω} = (2 / 5) ^ n)
    (hNX : IndepFun N (fun ω i ↦ X i ω) P) :
    ∫⁻ ω, 2 ^ N ω ∂P = 3 ∧
    ∫ ω, (Real.sign (1 / 2 - X 0 ω) + ∑ n ∈ Icc 1 (N ω),
      (Real.sign (1 / 2 - (∑ i ∈ range (2 ^ n), X i ω) / 2 ^ n) -
        Real.sign (1 / 2 - (∑ i ∈ range (2 ^ (n - 1)), X i ω) / 2 ^ (n - 1))) /
          (2 / 5) ^ n) ∂P = 1 ∧
    MemLp (fun ω ↦ Real.sign (1 / 2 - X 0 ω) + ∑ n ∈ Icc 1 (N ω),
      (Real.sign (1 / 2 - (∑ i ∈ range (2 ^ n), X i ω) / 2 ^ n) -
        Real.sign (1 / 2 - (∑ i ∈ range (2 ^ (n - 1)), X i ω) / 2 ^ (n - 1))) /
          (2 / 5) ^ n) 2 P ∧
    3 / 2 * P.real {ω | X 0 ω = 1} ≤
      ∫ ω, (Real.sign (1 / 2 - X 0 ω) + ∑ n ∈ Icc 1 (N ω),
        (Real.sign (1 / 2 - (∑ i ∈ range (2 ^ n), X i ω) / 2 ^ n) -
          Real.sign (1 / 2 - (∑ i ∈ range (2 ^ (n - 1)), X i ω) / 2 ^ (n - 1))) /
            (2 / 5) ^ n - 1) ^ 2 ∂P := by
  have h := integral_eq_sign_of_randomized_truncation (θ := 1 / 2) (by norm_num)
    X hXm hX01 hXp hind N hNm hNlaw hNX
  obtain ⟨h1, h2⟩ := h
  obtain ⟨-, hmean, hmem, -, -, -, -, hlow⟩ := h2 (by norm_num)
  have hS0 : ∀ ω, Real.sign (1 / 2 - (∑ i ∈ range (2 ^ 0), X i ω) / 2 ^ 0) =
      Real.sign (1 / 2 - X 0 ω) := fun ω ↦ by simp
  have hs : Real.sign (1 / 2 - 1 / 4 : ℝ) = 1 := Real.sign_of_pos (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1 (by norm_num)]
    norm_num
  · simp only [hS0] at hmean
    rw [hmean, Real.sign_of_pos (by norm_num)]
  · simp only [hS0] at hmem
    exact hmem
  · -- the first level errs exactly when the first sample is `1`
    have h0 := hlow 0
    simp only [hS0, hs] at h0
    have hset : {ω | Real.sign (1 / 2 - X 0 ω) ≠ 1} = {ω | X 0 ω = 1} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rcases hX01 0 ω with h | h <;> rw [h] <;> norm_num [Real.sign_of_pos, Real.sign_of_neg]
    rw [hset] at h0
    convert h0 using 1
    norm_num
    ring

-- The first theorem for an estimator whose sections are not integrable: the constant `1` with
-- the Lebesgue measure as the law of the seed.
example : ∃ p : unitInterval, (p : ℝ) ≠ 1 / 2 ∧
    9 / 10 < |∫ _z, (1 : ℝ) ∂((Measure.pi fun _ : Fin 1 ↦ bernoulliMeasure true false p).prod
      (volume : Measure ℝ)) - Real.sign (1 / 2 - p)| :=
  exists_lt_abs_integral_sub_sign volume (fun _ _ ↦ (1 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num)

end MathlibExtTest.Probability.BernoulliWassersteinGradient
