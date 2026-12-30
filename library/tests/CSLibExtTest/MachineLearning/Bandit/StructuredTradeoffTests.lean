/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.StructuredTradeoff

/-!
# Tests for the trade-off between two bandits that share an arm

* A policy with no regret on the first bandit has regret at least `b n / 2` on the second.
* With gaps `a = 1` and `b = 3`, a regret at most `1` on the first bandit forces a regret at least
  `3 (n e⁻⁸ / 2 - 1)` on the second.
* The setting of Bubeck, Perchet and Rigollet: a point mass at `0` on arm `0` and arm `1` with law
  `N(-Δ, 1)` or `N(Δ, 1)` gives `max (R₁, R₂) ≥ log (n Δ² / 2) / (4Δ)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace CSLibExtTest.MachineLearning.Bandit.StructuredTradeoff

open Cslib.MachineLearning.Bandit

/-- No regret on the first bandit forces regret at least `b n / 2` on the second. -/
example (ν₁ ν₂ : StochasticBandit 2) (π : Policy 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hint : Integrable (fun x : ℝ => x) (ν₁.law 0)) (h0 : ν₂.law 0 = ν₁.law 0)
    (h₁ : ν₁.law 1 = gaussianReal (ν₁.mean 0 - a) 1)
    (h₂ : ν₂.law 1 = gaussianReal (ν₁.mean 0 + b) 1) (n : ℕ) (hR : regret ν₁ π n = 0) :
    b * n / 2 ≤ regret ν₂ π n := by
  have h := (regret_tradeoff_of_shared_arm ν₁ ν₂ π ha hb hint h0 h₁ h₂ n).2
  rw [hR] at h
  simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one, sub_zero] at h
  linarith

/-- With gaps `1` and `3`, a regret at most `1` on the first bandit forces a regret at least
`3 (n e⁻⁸ / 2 - 1)` on the second. -/
example (ν₁ ν₂ : StochasticBandit 2) (π : Policy 2)
    (hint : Integrable (fun x : ℝ => x) (ν₁.law 0)) (h0 : ν₂.law 0 = ν₁.law 0)
    (h₁ : ν₁.law 1 = gaussianReal (ν₁.mean 0 - 1) 1)
    (h₂ : ν₂.law 1 = gaussianReal (ν₁.mean 0 + 3) 1) (n : ℕ) (hR : regret ν₁ π n ≤ 1) :
    3 * (n / 2 * Real.exp (-8) - 1) ≤ regret ν₂ π n := by
  have h := (regret_tradeoff_of_shared_arm ν₁ ν₂ π one_pos (by norm_num : (0 : ℝ) < 3) hint h0
    h₁ h₂ n).2
  have e : (1 + 3 : ℝ) ^ 2 * regret ν₁ π n / (2 * 1) = 8 * regret ν₁ π n := by ring
  rw [e, div_one] at h
  have hexp : Real.exp (-8) ≤ Real.exp (-(8 * regret ν₁ π n)) :=
    Real.exp_le_exp.2 (by linarith)
  have hn : (0 : ℝ) ≤ n / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hexp hn]

/-- The setting of Bubeck, Perchet and Rigollet: a point mass at `0` on arm `0`. -/
example (ν₁ ν₂ : StochasticBandit 2) (π : Policy 2) {Δ : ℝ} (hΔ : 0 < Δ)
    (h₁ : ν₁.law 0 = Measure.dirac 0 ∧ ν₁.law 1 = gaussianReal (-Δ) 1)
    (h₂ : ν₂.law 0 = Measure.dirac 0 ∧ ν₂.law 1 = gaussianReal Δ 1) (n : ℕ) :
    Real.log (n * Δ ^ 2 / 2) / (4 * Δ) ≤ max (regret ν₁ π n) (regret ν₂ π n) := by
  have hm : ν₁.mean 0 = 0 := by
    rw [StochasticBandit.mean, h₁.1, integral_dirac]
  refine max_regret_ge_of_shared_arm ν₁ ν₂ π hΔ ?_ (h₂.1.trans h₁.1.symm) ?_ ?_ n
  · rw [h₁.1]
    exact integrable_dirac (by simp)
  · rw [hm, zero_sub]; exact h₁.2
  · rw [hm, zero_add]; exact h₂.2

end CSLibExtTest.MachineLearning.Bandit.StructuredTradeoff
