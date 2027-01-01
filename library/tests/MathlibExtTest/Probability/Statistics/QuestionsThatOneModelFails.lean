/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.QuestionsThatOneModelFails
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.Probability.FiniteProbability
open MathlibExt.Probability.Statistics.QuestionsThatOneModelFails

namespace MathlibExtTest.Probability.Statistics.QuestionsThatOneModelFails

-- Two questions of weight $1/2$.
noncomputable def half : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-! ## The reversal: success probability one on half of the questions, zero on the others -/

-- The first model is right with probability one on the first question and zero on the second;
-- the second model is right with probability $2/5$ on both.
noncomputable def sure : Fin 2 → ℝ := ![1, 0]

-- On all questions: $1/2$ against $2/5$.
example : keptScore half sure sure 0 = 1 / 2 ∧ keptScore half sure (fun _ ↦ 2 / 5) 0 = 2 / 5 := by
  constructor <;> simp [keptScore, half, sure] <;> norm_num

-- Weighted by $k \ge 1$ failures: $0$ against $2/5$.
example (k : ℕ) (hk : 1 ≤ k) :
    keptScore half sure sure k = 0 ∧ keptScore half sure (fun _ ↦ 2 / 5) k = 2 / 5 := by
  have hk0 : k ≠ 0 := by omega
  constructor
  · simp [keptScore, half, sure, zero_pow hk0]
  · simp [keptScore, half, sure, zero_pow hk0]
    norm_num

-- The general reversal with $\beta = 2/5$ and $\mu = 1/2$.
example : ∃ w a : Fin 2 → ℝ, (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1 ∧ (∀ x, 0 ≤ a x ∧ a x ≤ 1) ∧
    ∑ x, w x * a x = 1 / 2 ∧ keptScore w a (fun _ ↦ 2 / 5) 0 < keptScore w a a 0 ∧
    ∀ k, 1 ≤ k → keptScore w a a k < keptScore w a (fun _ ↦ 2 / 5) k :=
  exists_order_reversal (by norm_num) (by norm_num) (by norm_num)

/-! ## Not the expected mean over a randomly kept set -/

-- Success probabilities $1/2$ and $0$ of the first model, $1$ and $0$ of the second, one
-- failure: $S_1 = 1/3$. Each question is kept independently with probability $1 - a(x)$: the
-- second one with probability one, the first one with probability $1/2$, so the expected mean of
-- the second model over the kept questions is $(1/2) \cdot 0 + (1/2) \cdot (1/2) = 1/4$.
example : keptScore half ![1 / 2, 0] ![1, 0] 1 = 1 / 3 := by
  simp [keptScore, half]
  norm_num

example : (1 / 2 : ℝ) * 0 + (1 / 2) * ((1 + 0) / 2) = 1 / 4 := by norm_num

/-! ## Two models after one failure -/

-- Success probabilities $1/2$ and $1/4$ of the first model and $1$ and $0$ of the second:
-- $S_1(a) = 7/20$ from $S_0(a) = 3/8$, $S_1(b) = 2/5$ from $S_0(b) = 1/2$ (`sure` is the second).
noncomputable def twoProbs : Fin 2 → ℝ := ![1 / 2, 1 / 4]

example : keptScore half twoProbs twoProbs 0 = 3 / 8 ∧ keptScore half twoProbs twoProbs 1 = 7 / 20 ∧
    keptScore half twoProbs sure 0 = 1 / 2 ∧ keptScore half twoProbs sure 1 = 2 / 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [keptScore, half, twoProbs, sure] <;> norm_num

-- Here $\mathrm{Cov}(a, b) = 1/16$ exceeds $\mathrm{Var}(a) = 1/64$, so the second model loses
-- more than the first: the change of the difference is $(1/64 - 1/16)/(5/8) = -3/40$.
theorem half_sum : ∑ x, half x = 1 := by
  simp [half]
  norm_num

theorem twoProbs_mean : ∑ x, half x * twoProbs x = 3 / 8 := by
  simp [half, twoProbs]
  norm_num

example : variance half twoProbs = 1 / 64 ∧ covariance half twoProbs sure = 1 / 16 := by
  constructor
  · rw [variance_eq_sub half_sum]
    simp [expectation, half, twoProbs]
    norm_num
  · rw [covariance_eq_sub half_sum]
    simp [expectation, half, twoProbs, sure]
    norm_num

example : (keptScore half twoProbs sure 1 - keptScore half twoProbs twoProbs 1) -
    (keptScore half twoProbs sure 0 - keptScore half twoProbs twoProbs 0) = -3 / 40 := by
  rw [(one_failure half_sum twoProbs (by rw [twoProbs_mean]; norm_num)).2.1 sure,
    twoProbs_mean, variance_eq_sub half_sum, covariance_eq_sub half_sum]
  simp [expectation, half, twoProbs, sure]
  norm_num

/-! ## Two failures -/

-- For $k = 2$: $D = 13/32$, $\mathrm{Cov}(b, (1 - a)^2) = -5/64$, $S_2(b) = 4/13$, and
-- $S_2(b) - S_0(b) = -5/26 = (-5/64)/(13/32)$ from the covariance formula.
example : ∑ x, half x * (1 - twoProbs x) ^ 2 = 13 / 32 ∧
    covariance half sure (fun x ↦ (1 - twoProbs x) ^ 2) = -5 / 64 ∧
    keptScore half twoProbs sure 2 = 4 / 13 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [half, twoProbs]
    norm_num
  · rw [covariance_eq_sub half_sum]
    simp [expectation, half, twoProbs, sure]
    norm_num
  · simp [keptScore, half, twoProbs, sure]
    norm_num

example : keptScore half twoProbs sure 2 - keptScore half twoProbs sure 0 = -5 / 26 := by
  have hD : ∑ x, half x * (1 - twoProbs x) ^ 2 = 13 / 32 := by
    simp [half, twoProbs]
    norm_num
  rw [(keptScore_sub_eq_covariance_div half_sum twoProbs sure 2 (by rw [hD]; norm_num)).1, hD,
    covariance_eq_sub half_sum]
  simp [expectation, half, twoProbs, sure]
  norm_num

/-! ## The first model alone -/

-- The formula $\mu - \mathrm{Var}(a)/(1 - \mu)$ for the first model alone.
example : keptScore half twoProbs twoProbs 1 = 3 / 8 - (1 / 64) / (1 - 3 / 8) := by
  have h := (one_failure half_sum twoProbs (by rw [twoProbs_mean]; norm_num)).1 twoProbs
  rw [h, twoProbs_mean, covariance_self, variance_eq_sub half_sum]
  simp [keptScore, expectation, half, twoProbs]
  norm_num

/-! ## A first model with success probability one everywhere -/

-- $S_0 = 1$ but $S_k = 0$ for $k \ge 1$, since the kept weight vanishes: this is why
-- $\mu < 1$ is assumed for the equality case.
example (k : ℕ) (hk : 1 ≤ k) :
    keptScore half (fun _ ↦ 1) (fun _ ↦ 1) 0 = 1 ∧
      keptScore half (fun _ ↦ 1) (fun _ ↦ 1) k = 0 := by
  have hk0 : k ≠ 0 := by omega
  constructor
  · simp [keptScore, half]
  · simp [keptScore, zero_pow hk0]

/-! ## Vanishing weights -/

-- All weights $0$: every value is $0$.
example (a m : Fin 2 → ℝ) (k : ℕ) : keptScore (fun _ ↦ 0) a m k = 0 := by
  simp [keptScore]

-- A vanishing kept weight with positive weights: $0$.
example (m : Fin 2 → ℝ) : keptScore half (fun _ ↦ 1) m 1 = 0 := by
  simp [keptScore]

/-! ## A constant model and the equality case -/

-- A model with constant success probability $2/5$ keeps $2/5$ for every $k$ when the kept weight
-- is nonzero.
example (k : ℕ) : keptScore half twoProbs (fun _ ↦ 2 / 5) k = 2 / 5 :=
  ((keptScore_sub_eq_covariance_div half_sum twoProbs (fun _ ↦ 2 / 5) k (by
    refine ne_of_gt (Finset.sum_pos (fun x _ ↦ ?_) Finset.univ_nonempty)
    fin_cases x <;> simp [half, twoProbs] <;> positivity)).2.2 (2 / 5)).1

-- Equality $S_1 = S_0$ when the success probability is the same on the questions of positive
-- weight, even if it differs on a question of weight zero.
example : keptScore ![1, 0] ![1 / 2, 1] ![1 / 2, 1] 1 =
    keptScore ![1, 0] ![1 / 2, 1] ![1 / 2, 1] 0 := by
  refine ((keptScore_self_le (w := ![1, 0]) (a := ![1 / 2, 1])
    (fun x ↦ by fin_cases x <;> simp) (fun x ↦ by fin_cases x <;> norm_num)).2
    (by simp) (by simp; norm_num)).2 ⟨1 / 2, fun x hx ↦ ?_⟩
  fin_cases x
  · simp
  · simp at hx

-- With $k = 0$ the value is the weighted mean.
example (w a m : Fin 3 → ℝ) (hw : ∑ x, w x = 1) : keptScore w a m 0 = ∑ x, w x * m x := by
  simp [keptScore, hw]

/-! ## Correction by inverse-probability multipliers -/

-- Success probabilities $1/2$ and $0$, one failure: the inverse-probability multipliers $2$ and
-- $1$ give back the weighted mean over all questions.
example (m : Fin 2 → ℝ) :
    (∑ x, half x * (1 - ![1 / 2, 0] x) ^ 1 * (m x / (1 - ![1 / 2, 0] x) ^ 1)) /
      (∑ x, half x * (1 - ![1 / 2, 0] x) ^ 1 * (1 / (1 - ![1 / 2, 0] x) ^ 1)) =
      keptScore half ![1 / 2, 0] m 0 :=
  (keptScore_reweight half ![1 / 2, 0] m 1).1 fun x _ ↦ by fin_cases x <;> norm_num

-- A question of weight $0$ with success probability one is allowed.
example (m : Fin 2 → ℝ) :
    (∑ x, ![1, 0] x * (1 - ![1 / 2, 1] x) ^ 1 * (m x / (1 - ![1 / 2, 1] x) ^ 1)) /
      (∑ x, ![1, 0] x * (1 - ![1 / 2, 1] x) ^ 1 * (1 / (1 - ![1 / 2, 1] x) ^ 1)) =
      keptScore ![1, 0] ![1 / 2, 1] m 0 :=
  (keptScore_reweight ![1, 0] ![1 / 2, 1] m 1).1 fun x hx ↦ by
    fin_cases x
    · norm_num
    · simp at hx

-- With a question answered right with probability one by the first model, the sums with the
-- weights $w(1 - a)$ do not see the second model there, while its weighted mean over all
-- questions moves by half the change.
example (m g : Fin 2 → ℝ) (c : ℝ) :
    ∑ x, half x * (1 - sure x) ^ 1 * (g x * Function.update m 0 (m 0 + c) x) =
      ∑ x, half x * (1 - sure x) ^ 1 * (g x * m x) ∧
    ∑ x, half x * Function.update m 0 (m 0 + c) x = ∑ x, half x * m x + c * (1 / 2) := by
  have h := (keptScore_reweight half sure m 1).2 0 c (by simp [sure]) le_rfl
  exact ⟨h.1 g, by simpa [half] using h.2⟩

end MathlibExtTest.Probability.Statistics.QuestionsThatOneModelFails
