/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.DiscountedCompletionTime

/-!
# Tests for a discounted reward at the end, or a cost for every step

For $\gamma = 9/10$, a sure completion at time $10$ has the reward $(9/10)^{10} \approx 0.349$, and
a completion at time $1$ or $21$ with probability $1/2$ each, of mean $11$, has the larger reward
$(9/10 + (9/10)^{21})/2 \approx 0.505$. For $\gamma = 99/100$, completing at time $1$ with
probability $1/2$ and never otherwise gives $99/200$, more than a certain completion at time $70$. A
constant time attains equality in Jensen's inequality. A time that is never reached has reward $0$
and cost $1/(1 - \gamma)$, and for $\gamma = 0$ a completion at time $0$ has reward $1$. Two laws
with the same right answers and wrong answers of lengths $1$ and $100$ have the same discounted
reward of right answers, which is at least the lower bound of the expansion. A completion at time
$1$ or $3$ with $\gamma = 1/2$ has step cost $11/8$, within the bound of its mean time $2$. The
inequality $\gamma^{\mathbb E T} \le \mathbb E[\gamma^T]$ follows from
the case of equality and the strict case.
-/

@[expose] public section

namespace MathlibExtTest.Probability.DiscountedCompletionTime

open MeasureTheory ProbabilityTheory MathlibExt.Probability.DiscountedCompletionTime
open MathlibExt.Probability (pgf)
open scoped ENNReal

-- The law that puts mass one half on each of two points.
@[nolint docBlame]
noncomputable def coin {α : Type*} [MeasurableSpace α] (a b : α) : Measure α :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b

-- The law of two equally likely points is a probability measure.
@[nolint docBlame]
instance coin.instIsProbabilityMeasure {α : Type*} [MeasurableSpace α] (a b : α) :
    IsProbabilityMeasure (coin a b) :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

-- The mean of a function under the law of two equally likely points.
@[nolint docBlame]
theorem integral_coin {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (a b : α)
    (f : α → ℝ) : ∫ x, f x ∂(coin a b) = (f a + f b) / 2 := by
  rw [coin, integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac]
  · simp
    ring
  · exact (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  · exact (integrable_dirac eNorm_lt_top).smul_measure (by simp)

-- Every function is integrable under the law of two equally likely points.
@[nolint docBlame]
theorem integrable_coin {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (a b : α)
    (f : α → ℝ) : Integrable f (coin a b) :=
  ((integrable_dirac eNorm_lt_top).smul_measure (by simp)).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure (by simp))

/-- For $\gamma = 9/10$, a completion at time $1$ or $21$ with probability $1/2$ each has a larger
reward than a sure completion at time $10$, although its mean is $11$. -/
example : goalReward (Measure.dirac (10 : ℕ∞)) id (9 / 10) <
    goalReward (coin (1 : ℕ∞) 21) id (9 / 10) := by
  rw [goalReward, goalReward, integral_coin, integral_dirac]
  simp only [id, discountAt]
  norm_num

/-- For $\gamma = 99/100$, completing at time $1$ with probability $1/2$ and never otherwise gives
$99/200$, more than $(99/100)^{70}$, the reward of a certain completion at time $70$. -/
example : goalReward (Measure.dirac (70 : ℕ∞)) id (99 / 100) <
    goalReward (coin (1 : ℕ∞) ⊤) id (99 / 100) ∧
    goalReward (coin (1 : ℕ∞) ⊤) id (99 / 100) = 99 / 200 := by
  rw [goalReward, goalReward, integral_coin, integral_dirac]
  simp only [id, discountAt]
  norm_num

/-- For $\gamma = 99/100$ and the coin between time $1$ and never, every time that is always at
least $n_0$ has a reward at most $\gamma^{n_0} < 99/200$, for some $n_0$. -/
example : ∃ n₀ : ℕ, (99 / 100 : ℝ) ^ n₀ < 99 / 200 ∧ ∀ T' : ℕ∞ → ℕ∞, Measurable T' →
    (∀ᵐ t ∂(coin (1 : ℕ∞) ⊤), (n₀ : ℕ∞) ≤ T' t) →
      goalReward (coin (1 : ℕ∞) ⊤) T' (99 / 100) ≤ (99 / 100) ^ n₀ := by
  have hG : goalReward (coin (1 : ℕ∞) ⊤) id (99 / 100) = 99 / 200 := by
    rw [goalReward, integral_coin]
    simp only [id, discountAt]
    norm_num
  have h := exists_goalReward_late_le (μ := coin (1 : ℕ∞) ⊤) (T := id) (γ := 99 / 100)
    (by norm_num) (by norm_num) (by rw [hG]; norm_num)
  rw [hG] at h
  exact h

/-- A constant completion time attains equality: $\mathbb E[\gamma^T] = \gamma^{\mathbb E T}$. -/
example : (9 / 10 : ℝ) ^ (∫ n, ((id n : ℕ) : ℝ) ∂(Measure.dirac (10 : ℕ))) =
    goalReward (Measure.dirac (10 : ℕ)) (fun n => ((id n : ℕ) : ℕ∞)) (9 / 10) :=
  ((goalReward_eq_rpow_iff measurable_id (integrable_dirac eNorm_lt_top) (by norm_num)
    (by norm_num)).2.1).2 ⟨10, by simp⟩

/-- A completion time that is never reached has reward $0$ and cost $1/(1 - \gamma)$. -/
example : goalReward (Measure.dirac (⊤ : ℕ∞)) id (9 / 10) = 0 ∧
    stepCost (Measure.dirac (⊤ : ℕ∞)) id (9 / 10) = 10 := by
  have hG : goalReward (Measure.dirac (⊤ : ℕ∞)) id (9 / 10) = 0 := by
    rw [goalReward, integral_dirac]
    simp [discountAt]
  refine ⟨hG, ?_⟩
  rw [(stepCost_affine_goalReward (μ := Measure.dirac (⊤ : ℕ∞)) measurable_id measurable_id
    (by rw [abs_of_pos (by norm_num)]; norm_num)).1, hG]
  norm_num

/-- For $\gamma = 0$, a completion at time $0$ has reward $0^0 = 1$ and a later one reward $0$. -/
example : goalReward (Measure.dirac (0 : ℕ∞)) id 0 = 1 ∧
    goalReward (Measure.dirac (1 : ℕ∞)) id 0 = 0 := by
  rw [goalReward, goalReward, integral_dirac, integral_dirac]
  simp [discountAt]

/-- The step cost of a completion at time $1$ or $3$ with $\gamma = 1/2$ is $(1 + 7/4)/2 = 11/8$,
within $(1/2) \cdot 3/2 = 3/4$ of the mean time $2$. -/
example : stepCost (coin (1 : ℕ) 3) (fun n => ((id n : ℕ) : ℕ∞)) (1 / 2) = 11 / 8 ∧
    (∫ n, ((id n : ℕ) : ℝ) ∂(coin (1 : ℕ) 3)) -
        stepCost (coin (1 : ℕ) 3) (fun n => ((id n : ℕ) : ℕ∞)) (1 / 2) ≤
      (1 - 1 / 2) * (∫ n, ((id n : ℕ) : ℝ) * (((id n : ℕ) : ℝ) - 1) ∂(coin (1 : ℕ) 3)) / 2 := by
  refine ⟨?_, (stepCost_mean_bounds (S := id) measurable_id measurable_id
    (integrable_coin _ _ _) (integrable_coin _ _ _) (by norm_num [abs_of_pos])).2.1⟩
  rw [stepCost, integral_coin]
  simp [stepCostAt, Finset.sum_range_succ]
  norm_num

/-- Two laws with the same right answers, of length $2$, and wrong answers of lengths $1$ and
$100$ have the same discounted reward of right answers, $\gamma^2/2$. -/
example (γ : ℝ) :
    ∫ x in {x : ℕ × Bool | x.2 = true}, γ ^ x.1 ∂(coin ((2 : ℕ), true) ((1 : ℕ), false)) =
      ∫ x in {x : ℕ × Bool | x.2 = true}, γ ^ x.1 ∂(coin ((2 : ℕ), true) ((100 : ℕ), false)) := by
  have h : ∀ n : ℕ, ∫ x in {x : ℕ × Bool | x.2 = true}, γ ^ x.1 ∂(coin ((2 : ℕ), true) (n, false))
      = γ ^ 2 / 2 := by
    intro n
    rw [← integral_indicator (MeasurableSet.of_discrete), integral_coin]
    simp [Set.indicator]
  rw [h, h]

/-- At $\gamma = 1/2$, right answers of length $2$ with probability $1/2$ have a discounted reward
at least $\Pr(R) - (1 - \gamma)\,\mathbb E[T \mathbf 1_R]$. -/
example : (coin ((2 : ℕ), true) ((100 : ℕ), false)).real {x | x.2 = true} -
      (1 - 1 / 2) * ∫ x in {x : ℕ × Bool | x.2 = true}, (x.1 : ℝ)
        ∂(coin ((2 : ℕ), true) ((100 : ℕ), false)) ≤
    ∫ x in {x : ℕ × Bool | x.2 = true}, (1 / 2 : ℝ) ^ x.1
      ∂(coin ((2 : ℕ), true) ((100 : ℕ), false)) :=
  (setIntegral_discount_bounds (T := Prod.fst) measurable_fst (integrable_coin _ _ _)
    MeasurableSet.of_discrete (by norm_num [abs_of_pos])).1

/-- The inequality $\gamma^{\mathbb E T} \le \mathbb E[\gamma^T]$ for $0 < \gamma < 1$ follows from
the case of equality and the strict case. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → ℕ)
    (hT : Measurable T) (hint : Integrable (fun ω => (T ω : ℝ)) μ) (γ : ℝ) (h0 : 0 < γ)
    (h1 : γ < 1) : γ ^ (∫ ω, (T ω : ℝ) ∂μ) ≤ pgf T μ γ := by
  obtain ⟨hG, heq, hlt⟩ := goalReward_eq_rpow_iff hT hint h0 h1
  rw [← hG]
  by_cases h : ∃ c : ℕ, ∀ᵐ ω ∂μ, T ω = c
  · exact (heq.2 h).le
  · exact (hlt h).le

end MathlibExtTest.Probability.DiscountedCompletionTime
