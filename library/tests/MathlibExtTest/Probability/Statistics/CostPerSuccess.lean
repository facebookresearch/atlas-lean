/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.CostPerSuccess
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Estimating the cost per solved problem: examples

* Leaving out the failures: success with probability `1/10` at cost `1` and failure at cost `10`
  give a mean cost of the successes of `1` against a cost per success of `91`.
* Two independent attempts, each solved with probability `1/2` at cost `1` and failed at cost `3`
  (cost per success `4`): for `λ = 2` the exact probability of `∑ C ≤ 2 ∑ S` is `1/4`, below the
  bound `exp (-4/25)`; for `λ = 0` the exact probability is `0`, below `exp (-16/9)`.
* With every success equal to `1` the estimate is the mean cost.
* The exponent written with the cost per success; every `λ` between two costs per success can be
  used; on the event of the comparison the first group has a positive total success.
-/

namespace MathlibExtTest.CostPerSuccess

open MathlibExt.Probability.Statistics.CostPerSuccess MeasureTheory ProbabilityTheory Real
open scoped ENNReal

/-! ### Leaving out the failures -/

/-- Success with probability `1/10`, failure with probability `9/10`. -/
@[nolint docBlame]
noncomputable def tenth : Measure Bool :=
  (1 / 10 : ℝ≥0∞) • Measure.dirac true + (9 / 10 : ℝ≥0∞) • Measure.dirac false

-- The integral of a function of the outcome.
theorem integral_tenth (f : Bool → ℝ) : ∫ b, f b ∂tenth = f true / 10 + 9 * f false / 10 := by
  have h1 : Integrable f ((1 / 10 : ℝ≥0∞) • Measure.dirac true) := by
    have : IsFiniteMeasure ((1 / 10 : ℝ≥0∞) • Measure.dirac true) := by
      constructor
      rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.div_lt_top (by norm_num) (by norm_num)
    exact Integrable.of_finite
  have h2 : Integrable f ((9 / 10 : ℝ≥0∞) • Measure.dirac false) := by
    have : IsFiniteMeasure ((9 / 10 : ℝ≥0∞) • Measure.dirac false) := by
      constructor
      rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.div_lt_top (by norm_num) (by norm_num)
    exact Integrable.of_finite
  rw [tenth, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_div]
  ring

-- Success at cost `1`, failure at cost `10`: the successes cost `1` on average, while the cost per
-- success is `91`, and the first is the smaller one.
example :
    let C : Bool → ℝ := fun b ↦ if b then 1 else 10
    let S : Bool → ℝ := fun b ↦ if b then 1 else 0
    (∫ b, (C * S) b ∂tenth) / (∫ b, S b ∂tenth) = 1 ∧ (∫ b, C b ∂tenth) / (∫ b, S b ∂tenth) = 91 ∧
      (∫ b, (C * S) b ∂tenth) / (∫ b, S b ∂tenth) ≤ (∫ b, C b ∂tenth) / (∫ b, S b ∂tenth) := by
  intro C S
  have hCS : (∫ b, (C * S) b ∂tenth) = 1 / 10 := by
    rw [integral_tenth]; simp [C, S]
  have hS : (∫ b, S b ∂tenth) = 1 / 10 := by
    rw [integral_tenth]; simp [S]
  have hC : (∫ b, C b ∂tenth) = 91 / 10 := by
    rw [integral_tenth]; norm_num [C]
  refine ⟨by rw [hCS, hS]; norm_num, by rw [hC, hS]; norm_num, ?_⟩
  have : IsFiniteMeasure tenth := by
    constructor; simp [tenth, ENNReal.div_lt_top]
  refine (success_cost_le_cost_per_success Integrable.of_finite
    (Measurable.of_discrete).aestronglyMeasurable (Filter.Eventually.of_forall fun b ↦ ?_)
    (Filter.Eventually.of_forall fun b ↦ ?_) (by rw [hS]; norm_num)).1
  · cases b <;> norm_num [C]
  · cases b <;> norm_num [S]

/-! ### Two attempts -/

/-- A fair coin on `Bool`. -/
@[nolint docBlame]
noncomputable def coin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

-- The fair coin is a probability measure.
instance coin_isProbabilityMeasure : IsProbabilityMeasure coin := by
  constructor
  simp only [coin, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

-- The integral of a function of a toss.
theorem integral_coin (f : Bool → ℝ) : ∫ b, f b ∂coin = (f true + f false) / 2 := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := by
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := by
      constructor
      rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.div_lt_top (by norm_num) (by norm_num)
    exact Integrable.of_finite
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := by
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := by
      constructor
      rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.div_lt_top (by norm_num) (by norm_num)
    exact Integrable.of_finite
  rw [coin, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp
  ring

/-- The cost of attempt `i`: `1` when solved, `3` when failed. -/
@[nolint docBlame]
def cost (i : Fin 2) (ω : Fin 2 → Bool) : ℝ := if ω i then 1 else 3

/-- The success of attempt `i`. -/
@[nolint docBlame]
def succ (i : Fin 2) (ω : Fin 2 → Bool) : ℝ := if ω i then 1 else 0

-- The hypotheses of the deviation bound for the two attempts: independent pairs, costs in
-- `[0, 3]`, successes in `[0, 1]`, cost sum `2 * 2` and success sum `2 * (1/2)`.
theorem two_attempts_hyp :
    iIndepFun (fun i ω ↦ (cost i ω, succ i ω)) (Measure.pi fun _ : Fin 2 ↦ coin) ∧
    (∀ i, AEMeasurable (cost i) (Measure.pi fun _ : Fin 2 ↦ coin)) ∧
    (∀ i, AEMeasurable (succ i) (Measure.pi fun _ : Fin 2 ↦ coin)) ∧
    (∀ i, ∀ᵐ ω ∂(Measure.pi fun _ : Fin 2 ↦ coin), cost i ω ∈ Set.Icc 0 3) ∧
    (∀ i, ∀ᵐ ω ∂(Measure.pi fun _ : Fin 2 ↦ coin), succ i ω ∈ Set.Icc 0 1) ∧
    ∑ i, ∫ ω, cost i ω ∂(Measure.pi fun _ : Fin 2 ↦ coin) = (2 : ℕ) * 2 ∧
    ∑ i, ∫ ω, succ i ω ∂(Measure.pi fun _ : Fin 2 ↦ coin) = (2 : ℕ) * (1 / 2) := by
  have hcost : ∀ i, ∫ ω, cost i ω ∂(Measure.pi fun _ : Fin 2 ↦ coin) = 2 := fun i ↦ by
    rw [show cost i = fun ω ↦ (fun b : Bool ↦ if b then (1 : ℝ) else 3) (ω i) from rfl,
      integral_comp_eval (Measurable.of_discrete).aestronglyMeasurable, integral_coin]
    norm_num
  have hsucc : ∀ i, ∫ ω, succ i ω ∂(Measure.pi fun _ : Fin 2 ↦ coin) = 1 / 2 := fun i ↦ by
    rw [show succ i = fun ω ↦ (fun b : Bool ↦ if b then (1 : ℝ) else 0) (ω i) from rfl,
      integral_comp_eval (Measurable.of_discrete).aestronglyMeasurable, integral_coin]
    norm_num
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ Filter.Eventually.of_forall fun ω ↦ ?_,
    fun i ↦ Filter.Eventually.of_forall fun ω ↦ ?_, ?_, ?_⟩
  · exact iIndepFun_pi (X := fun _ b ↦ ((if b = true then (1 : ℝ) else 3),
      (if b = true then (1 : ℝ) else 0))) fun _ ↦ (Measurable.of_discrete).aemeasurable
  · exact (Measurable.of_discrete).aemeasurable
  · exact (Measurable.of_discrete).aemeasurable
  · simp only [cost, Set.mem_Icc]
    split_ifs <;> norm_num
  · simp only [succ, Set.mem_Icc]
    split_ifs <;> norm_num
  · norm_num [hcost]
  · norm_num [hsucc]

-- For `λ = 2` the bound is `exp (-4/25)`, and the exact probability is `1/4`: both attempts must
-- be solved.
example : (Measure.pi fun _ : Fin 2 ↦ coin).real
      {ω | ∑ i, cost i ω ≤ 2 * ∑ i, succ i ω} = 1 / 4 ∧
    (Measure.pi fun _ : Fin 2 ↦ coin).real {ω | ∑ i, cost i ω ≤ 2 * ∑ i, succ i ω} ≤
      exp (-4 / 25) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := two_attempts_hyp
  have hset : {ω : Fin 2 → Bool | ∑ i, cost i ω ≤ 2 * ∑ i, succ i ω} =
      Set.pi Set.univ fun _ ↦ {true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff,
      forall_const, Fin.sum_univ_two, cost, succ, Fin.forall_fin_two]
    cases ω 0 <;> cases ω 1 <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [hset, measureReal_def, Measure.pi_pi, Fin.prod_univ_two]
    simp [coin, ENNReal.toReal_inv]
    norm_num
  · have h := (cost_per_success_deviation h1 h2 h3 h4 h5 h6 h7 (t := 2) (by norm_num)).1
      (by norm_num)
    convert h using 2
    norm_num

-- For `λ = 0` the bound is `exp (-16/9)`, and the exact probability is `0`: costs are positive.
example : (Measure.pi fun _ : Fin 2 ↦ coin).real
      {ω | ∑ i, cost i ω ≤ 0 * ∑ i, succ i ω} = 0 ∧
    (Measure.pi fun _ : Fin 2 ↦ coin).real {ω | ∑ i, cost i ω ≤ 0 * ∑ i, succ i ω} ≤
      exp (-16 / 9) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := two_attempts_hyp
  have hset : {ω : Fin 2 → Bool | ∑ i, cost i ω ≤ 0 * ∑ i, succ i ω} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, zero_mul, Fin.sum_univ_two, cost, Set.mem_empty_iff_false,
      iff_false, not_le]
    split_ifs <;> norm_num
  refine ⟨by rw [hset, measureReal_empty], ?_⟩
  have h := (cost_per_success_deviation h1 h2 h3 h4 h5 h6 h7 (t := 0) le_rfl).1 (by norm_num)
  convert h using 2
  norm_num

/-! ### Degenerate and algebraic cases -/

-- With every success equal to `1` the estimate is the mean cost, and it is at most `λ` exactly
-- when `∑ (C i - λ) ≤ 0`.
example {n : ℕ} (hn : 0 < n) (C : Fin n → ℝ) (t : ℝ) :
    (∑ i, C i) / ∑ _i : Fin n, (1 : ℝ) = (∑ i, C i) / n ∧
    ((∑ i, C i) / ∑ _i : Fin n, (1 : ℝ) ≤ t ↔ ∑ i, (C i - t * 1) ≤ 0) := by
  refine ⟨by simp, ((ratio_le_iff_sum_sub_nonpos C (fun _ ↦ 1) t).1 ?_).1⟩
  simp [hn]

-- The exponent written with the cost per success `c / p`: `(λ p - c)² = p² (λ - c / p)²`.
example {c p t : ℝ} (hp : p ≠ 0) : (t * p - c) ^ 2 = p ^ 2 * (t - c / p) ^ 2 := by
  field_simp

-- Every `λ` between two costs per success satisfies the hypotheses of the comparison.
example {c₁ p₁ c₂ p₂ t : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (h₁ : c₁ / p₁ < t)
    (h₂ : t < c₂ / p₂) : c₁ ≤ t * p₁ ∧ t * p₂ ≤ c₂ := by
  rw [div_lt_iff₀ hp₁] at h₁
  rw [lt_div_iff₀ hp₂] at h₂
  exact ⟨h₁.le, h₂.le⟩

-- On the event of the comparison the first group has a positive total success.
example {n : ℕ} (C S : Fin n → ℝ) (hC : ∀ i, 0 ≤ C i) {t : ℝ} (ht : 0 ≤ t)
    (h : ∑ i, C i < t * ∑ i, S i) : 0 < ∑ i, S i := by
  have h0 : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ ↦ hC i
  by_contra hS
  push Not at hS
  nlinarith

end MathlibExtTest.CostPerSuccess
