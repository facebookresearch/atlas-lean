/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.KLBudgetHeavyTail
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Tests for relative-entropy budgets and heavy-tailed rewards

* A bounded reward: no budget `ε > 0` makes its expectation unbounded.
* The law on `ℕ` with weights `2^{-(n+1)}` and the reward `U(n) = (n + 1)^2`: every exponential
  moment of `U` is infinite, so for the budget `ε = 1/1000` there is a probability measure `Q`
  with `KL(Q ‖ P) ≤ 1/1000` and `∫ U dQ ≥ 1000`.
* The same law and the reward `U(n) = 4^n`, whose mean is infinite: the same conclusion holds.
-/

open MeasureTheory Real _root_.InformationTheory MathlibExt.InformationTheory.KLBudgetHeavyTail
open scoped ENNReal

namespace MathlibExtTest.InformationTheory.KLBudgetHeavyTail

/-- A bounded reward: no budget `ε > 0` makes its expectation unbounded. -/
example {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {U : α → ℝ}
    (hU : Measurable U) {C : ℝ} (hC : ∀ x, |U x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ M : ℝ, ∃ Q : Measure α, IsProbabilityMeasure Q ∧ klDiv Q P ≤ ENNReal.ofReal ε ∧
      Integrable U Q ∧ M ≤ ∫ x, U x ∂Q := by
  intro hunb
  have hheavy := (klBudget_heavyTail_iff P hU).2.1.2 ⟨ε, hε, hunb⟩ 1 one_pos
  have hfin : ∫⁻ x, ENNReal.ofReal (exp (1 * U x)) ∂P ≤ ENNReal.ofReal (exp C) := by
    calc ∫⁻ x, ENNReal.ofReal (exp (1 * U x)) ∂P ≤ ∫⁻ _, ENNReal.ofReal (exp C) ∂P :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
            (exp_le_exp.2 (by rw [one_mul]; exact (le_abs_self _).trans (hC x)))
      _ = ENNReal.ofReal (exp C) := by simp
  exact absurd hheavy (hfin.trans_lt ENNReal.ofReal_lt_top).ne

/-- The law on `ℕ` with weights `2^{-(n+1)}`. -/
noncomputable def geomLaw : Measure ℕ :=
  Measure.sum fun n ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac n

theorem lintegral_geomLaw (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, f n ∂geomLaw = ∑' n, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) * f n := by
  simp only [geomLaw, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

instance : IsProbabilityMeasure geomLaw := by
  constructor
  rw [← lintegral_one, lintegral_geomLaw]
  simp only [mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
    ((summable_nat_add_iff 1).2 summable_geometric_two)]
  simp_rw [pow_succ']
  rw [tsum_mul_left, tsum_geometric_two]
  norm_num

/-- Every exponential moment of `U(n) = (n + 1)^2` is infinite. -/
theorem geomLaw_heavy (s : ℝ) (hs : 0 < s) :
    ∫⁻ n, ENNReal.ofReal (exp (s * ((n : ℝ) + 1) ^ 2)) ∂geomLaw = ∞ := by
  rw [lintegral_geomLaw]
  by_contra hfin
  have hlt := (tendsto_order.1 (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin)).2 1 one_pos
  have hge : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) *
        ENNReal.ofReal (exp (s * ((n : ℝ) + 1) ^ 2)) := by
    refine Filter.eventually_atTop.2 ⟨⌈1 / s⌉₊, fun n hn ↦ ?_⟩
    have h1 : 1 ≤ s * ((n : ℝ) + 1) := by
      have h := (Nat.le_ceil (1 / s)).trans (by exact_mod_cast hn : (⌈1 / s⌉₊ : ℝ) ≤ n)
      rw [div_le_iff₀ hs] at h
      nlinarith
    have h2 : (2 : ℝ) ^ (n + 1) ≤ exp (s * ((n : ℝ) + 1) ^ 2) := by
      calc (2 : ℝ) ^ (n + 1) ≤ exp 1 ^ (n + 1) :=
            pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) _
        _ = exp ((n : ℝ) + 1) := by rw [← exp_nat_mul, mul_one]; push_cast; ring_nf
        _ ≤ exp (s * ((n : ℝ) + 1) ^ 2) := exp_le_exp.2
            (by nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)])
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 : ℝ) = (1 / 2) ^ (n + 1) * 2 ^ (n + 1) := by rw [← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  obtain ⟨n, hn1, hn2⟩ := (hlt.and hge).exists
  exact absurd hn1 (not_lt.2 hn2)

/-- For the budget `ε = 1/1000` there is a probability measure `Q` with `KL(Q ‖ P) ≤ 1/1000`
under which the expected reward is at least `1000`. -/
example : ∃ Q : Measure ℕ, IsProbabilityMeasure Q ∧
    klDiv Q geomLaw ≤ ENNReal.ofReal (1 / 1000) ∧
    Integrable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) Q ∧ 1000 ≤ ∫ n, ((n : ℝ) + 1) ^ 2 ∂Q :=
  (klBudget_heavyTail_iff geomLaw (measurable_of_countable _)).1.1 geomLaw_heavy (1 / 1000)
    (by norm_num) 1000

theorem sq_le_four_pow (n : ℕ) : ((n : ℝ) + 1) ^ 2 ≤ 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    rw [pow_succ' (4 : ℝ) k]
    nlinarith

/-- The reward `U(n) = 4^n` has infinite mean. -/
theorem lintegral_four_pow_geomLaw : ∫⁻ n, ENNReal.ofReal ((4 : ℝ) ^ n) ∂geomLaw = ∞ := by
  rw [lintegral_geomLaw]
  refine eq_top_mono (tsum_le_tsum fun n ↦ ?_)
    (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (by norm_num : ENNReal.ofReal (1 / 2) ≠ 0))
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  have h : (1 / 2 : ℝ) ^ (n + 1) * 4 ^ n = 2 ^ n / 2 := by
    rw [pow_succ, show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
    linear_combination (2 ^ n / 2 : ℝ) * h1
  rw [h]
  linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]

/-- Every exponential moment of `U(n) = 4^n` is infinite. -/
theorem four_pow_heavy (s : ℝ) (hs : 0 < s) :
    ∫⁻ n, ENNReal.ofReal (exp (s * (4 : ℝ) ^ n)) ∂geomLaw = ∞ :=
  eq_top_mono (lintegral_mono fun n ↦ ENNReal.ofReal_le_ofReal (exp_le_exp.2
    (mul_le_mul_of_nonneg_left (sq_le_four_pow n) hs.le))) (geomLaw_heavy s hs)

/-- A reward of infinite mean: for the budget `ε = 1/1000` there is a probability measure `Q` with
`KL(Q ‖ P) ≤ 1/1000` under which the reward is integrable with expectation at least `1000`. -/
example : ∃ Q : Measure ℕ, IsProbabilityMeasure Q ∧
    klDiv Q geomLaw ≤ ENNReal.ofReal (1 / 1000) ∧
    Integrable (fun n : ℕ ↦ (4 : ℝ) ^ n) Q ∧ 1000 ≤ ∫ n, (4 : ℝ) ^ n ∂Q :=
  (klBudget_heavyTail_iff geomLaw (measurable_of_countable _)).1.1 four_pow_heavy (1 / 1000)
    (by norm_num) 1000

end MathlibExtTest.InformationTheory.KLBudgetHeavyTail
