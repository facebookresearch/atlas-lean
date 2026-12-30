/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.TwoStageAllocation

/-!
# Tests for the two-stage allocation

* Exact values of the rule: the share is `1/2` when both variance estimates are `0`; the
  allocation rounds `n r` to the nearest integer (`alloc 10 2 1 3 = 3`) and moves it into
  `[m, n - m]` (`alloc 10 2 1 0 = 8`); the unbiased empirical variance of `0, 1` is `1/2`.
* With constant samples, `θ = 1/4` and `n = 8`, each arm gets `4` samples and both estimates are
  exact.
* The regret: by the theorem, `n² (max_k E[(μ̂_k - μ_k)²] - (σ₀² + σ₁²)/n) ≤ C`.
-/

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit.TwoStageAllocation

namespace CSLibExtTest.MachineLearning.Bandit.TwoStageAllocation

theorem ratio_zero_zero : ratio 0 0 = 1 / 2 := by simp [ratio]

theorem alloc_rounds : alloc 10 2 1 3 = 3 := by
  have h : ⌊((10 : ℕ) : ℝ) * ratio 1 3 + 1 / 2⌋₊ = 3 := by
    rw [Nat.floor_eq_iff (by norm_num [ratio])]
    norm_num [ratio]
  rw [alloc, h]
  decide

theorem alloc_clips : alloc 10 2 1 0 = 8 := by
  have h : ⌊((10 : ℕ) : ℝ) * ratio 1 0 + 1 / 2⌋₊ = 10 := by
    rw [Nat.floor_eq_iff (by norm_num [ratio])]
    norm_num [ratio]
  rw [alloc, h]
  decide

theorem empVar_zero_one : empVar 2 (fun i => (i : ℝ)) = 1 / 2 := by
  rw [empVar, MathlibExt.Probability.FiniteProbability.sampleVarUnbiased_eq_sum_div,
    MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div]
  norm_num [Fin.sum_univ_two]

theorem samples_const (k : Fin 2) : samples (1 / 4) 8 (fun _ _ => (1 / 2 : ℝ)) k = 4 := by
  have hm : ⌊(1 / 4 : ℝ) * ((8 : ℕ) : ℝ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hv : empVar 2 (fun _ => (1 / 2 : ℝ)) = 0 := by
    rw [empVar, MathlibExt.Probability.FiniteProbability.sampleVarUnbiased_eq_sum_div,
      MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div]
    norm_num
  have ha : alloc 8 2 0 0 = 4 := by
    have h : ⌊((8 : ℕ) : ℝ) * ratio 0 0 + 1 / 2⌋₊ = 4 := by
      rw [Nat.floor_eq_iff (by norm_num [ratio])]
      norm_num [ratio]
    rw [alloc, h]
    decide
  simp only [samples]
  rw [hm, hv, ha]
  fin_cases k <;> rfl

theorem estimate_const (k : Fin 2) : estimate (1 / 4) 8 (fun _ _ => (1 / 2 : ℝ)) k = 1 / 2 := by
  rw [estimate, samples_const]
  simp

/-- The regret of the two-stage rule, the largest of the two errors minus
$(\sigma_0^2 + \sigma_1^2)/n$, the error for numbers of samples proportional to the variances and
not rounded to integers, is at most $C/n^2$. -/
theorem two_stage_regret {θ κ s : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (hs : 0 < s) :
    ∃ C : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (x : Fin 2 → ℕ → Ω → ℝ) (μ σ2 : Fin 2 → ℝ),
      (∀ k j, Measurable (x k j)) → iIndepFun (fun p : Fin 2 × ℕ => x p.1 p.2) P →
      (∀ k j ω, x k j ω ∈ Set.Icc (0 : ℝ) 1) → (∀ k j, ∫ ω, x k j ω ∂P = μ k) →
      (∀ k j, ∫ ω, (x k j ω - μ k) ^ 2 ∂P = σ2 k) → (∀ k, s ≤ σ2 k) →
      (∀ k, θ + κ ≤ σ2 k / (σ2 0 + σ2 1)) → ∀ n : ℕ, 2 ≤ θ * n →
        (n : ℝ) ^ 2 * (max (∫ ω, (estimate θ n (fun k j => x k j ω) 0 - μ 0) ^ 2 ∂P)
          (∫ ω, (estimate θ n (fun k j => x k j ω) 1 - μ 1) ^ 2 ∂P) - (σ2 0 + σ2 1) / n) ≤
          C := by
  obtain ⟨C, hC⟩ := two_stage_allocation.{0} hθ hκ hs
  refine ⟨C, fun P _ x μ σ2 hx hind hx01 hμ hσ hs' hl n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hθ.le (not_lt.1 h)
    linarith
  have h0 := (abs_le.1 (hC P x μ σ2 hx hind hx01 hμ hσ hs' hl n hn 0)).2
  have h1 := (abs_le.1 (hC P x μ σ2 hx hind hx01 hμ hσ hs' hl n hn 1)).2
  have hmax : max (∫ ω, (estimate θ n (fun k i => x k i ω) 0 - μ 0) ^ 2 ∂P)
      (∫ ω, (estimate θ n (fun k i => x k i ω) 1 - μ 1) ^ 2 ∂P) - (σ2 0 + σ2 1) / n ≤
      C / n ^ 2 := by
    rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith)
  calc (n : ℝ) ^ 2 * (max (∫ ω, (estimate θ n (fun k i => x k i ω) 0 - μ 0) ^ 2 ∂P)
        (∫ ω, (estimate θ n (fun k i => x k i ω) 1 - μ 1) ^ 2 ∂P) - (σ2 0 + σ2 1) / n)
      ≤ (n : ℝ) ^ 2 * (C / n ^ 2) := mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = C := by field_simp

end CSLibExtTest.MachineLearning.Bandit.TwoStageAllocation
