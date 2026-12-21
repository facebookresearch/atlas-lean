/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.SuccessiveElimination.Confidence
import all CSLibExtTest.MachineLearning.Bandit.CanonicalModelTests
import all CSLibExtTest.MachineLearning.Bandit.CanonicalModelBernoulliTests

/-!
# Confidence event of successive elimination: tests

* The confidence radius after no sample is `0`; for one arm, `δ = 1/5` and one sample its square
  is `log 25`; for two arms, `δ = 1/10` and `1000` samples it is less than `1/4`.
* With no arm, the confidence event holds at all stacks.
* Point masses at numbers in `[0, 1]` (the bandit `diracBandit` of the canonical-model tests)
  give bandits with rewards in `[0, 1]`, so the hypotheses of
  `one_sub_le_measureReal_isConfidenceEvent` are satisfiable; for two such arms and `δ = 1/10`
  the event has probability at least `9/10`.
* For such a bandit and `0 < δ < 1`, the event holds at the stacks whose entries all equal the
  means, so it is not empty.
* A Bernoulli A/B experiment: two arms paying `1` with probabilities `1/4` and `3/4` and `0`
  otherwise (the bandit `bernoulliBandit` of the canonical-model tests), with `δ = 1/10` and
  `1000` samples of each arm.
  - `measureReal_radius_le_abs_le`: the mean of the first `1000` rewards of the second arm is at
    distance at least the radius from `3/4` with probability at most `1/50000000`; this event
    contains the stacks whose entries all equal `1`, so it is not empty.
  - `one_sub_le_measureReal_isConfidenceEvent`: the confidence event has probability at least
    `9/10`; on it, the mean of the first `1000` rewards of the first arm is below that of the
    second arm, so the two empirical means are in the order of the arm means with probability at
    least `9/10`.
  - `measurableSet_isConfidenceEvent`: the confidence event fails with probability at most
    `1/10`.
  - The confidence event fails at the stacks whose entries all equal `1`.
-/

namespace CSLibExtTest.MachineLearning.SuccessiveElimination

open MeasureTheory ProbabilityTheory Real
open Cslib.MachineLearning Cslib.MachineLearning.Bandit Cslib.MachineLearning.SuccessiveElimination
open CSLibExtTest.MachineLearning.Bandit CSLibExtTest.MachineLearning.Bandit.Bernoulli

variable {k : ℕ}

/-! ## The radius -/

/-- The confidence radius after no sample is `0`. -/
example (k : ℕ) (δ : ℝ) : radius k δ 0 = 0 := by
  simp [radius]

/-- For one arm, `δ = 1/5` and one sample, the square of the radius is `log 25`. -/
example : radius 1 (1 / 5) 1 ^ 2 = Real.log 25 := by
  rw [radius, Real.sq_sqrt]
  · norm_num
  · have h : (0 : ℝ) ≤ Real.log 25 := Real.log_nonneg (by norm_num)
    norm_num
    linarith

/-- For two arms, `δ = 1/10` and `1000` samples, the confidence radius is less than `1/4`. -/
theorem radius_two_tenth_thousand_lt : radius 2 (1 / 10) 1000 < 1 / 4 := by
  have hlog : Real.log (5 * ((2 : ℕ) : ℝ) * ((1000 : ℕ) : ℝ) ^ 2 / (1 / 10)) < 125 / 2 :=
    calc Real.log (5 * ((2 : ℕ) : ℝ) * ((1000 : ℕ) : ℝ) ^ 2 / (1 / 10))
        ≤ Real.log ((2 : ℝ) ^ 27) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 27 * Real.log 2 := by exact_mod_cast Real.log_pow (2 : ℝ) 27
      _ ≤ 27 * (2 - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
      _ < 125 / 2 := by norm_num
  have hpos : (0 : ℝ) < ((1000 : ℕ) : ℝ) := by norm_num
  have h4 : (1 / 4 : ℝ) ^ 2 * ((1000 : ℕ) : ℝ) = 125 / 2 := by norm_num
  rw [radius, Real.sqrt_lt' (by norm_num), div_lt_iff₀ hpos, h4]
  exact hlog

/-! ## The event -/

/-- With no arm, the confidence event holds at all stacks. -/
example (ν : StochasticBandit 0) (δ : ℝ) (x : ℕ → Fin 0 → ℝ) : IsConfidenceEvent ν δ x :=
  fun _ _ i ↦ i.elim0

/-- Point masses at numbers in `[0, 1]` give rewards in `[0, 1]`. -/
theorem ae_mem_Icc_diracBandit (c : Fin k → ℝ) (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1) (i : Fin k) :
    ∀ᵐ r ∂(diracBandit c).law i, r ∈ Set.Icc (0 : ℝ) 1 :=
  (ae_dirac_iff measurableSet_Icc).2 (hc i)

/-- For two arms with deterministic rewards `1` and `0` and `δ = 1/10`, the confidence event has
probability at least `9/10`. -/
example : 9 / 10 ≤ (UCB.stackLaw (diracBandit ![(1 : ℝ), 0])).real
    {x | IsConfidenceEvent (diracBandit ![(1 : ℝ), 0]) (1 / 10) x} := by
  have h := one_sub_le_measureReal_isConfidenceEvent (ν := diracBandit ![(1 : ℝ), 0])
    (ae_mem_Icc_diracBandit _ fun i ↦ by fin_cases i <;> simp) (δ := 1 / 10) (by norm_num)
  linarith

/-- For deterministic rewards and `0 < δ < 1`, the confidence event holds at the stacks whose
entries all equal the means. -/
example (c : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    IsConfidenceEvent (diracBandit c) δ (fun _ i ↦ c i) := by
  intro s hs i
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  simp only [UCB.empMean, Finset.sum_const, Finset.card_range, nsmul_eq_mul, diracBandit_mean]
  rw [mul_div_cancel_left₀ _ (by positivity), sub_self, abs_zero, radius]
  refine Real.sqrt_pos.2 (div_pos (Real.log_pos ?_) (by positivity))
  rw [lt_div_iff₀ hδ]
  nlinarith

/-! ## A Bernoulli A/B experiment -/

/-- The success probabilities `1/4` and `3/4` of the two arms. -/
noncomputable def abProb : Fin 2 → unitInterval :=
  ![⟨1 / 4, by norm_num⟩, ⟨3 / 4, by norm_num⟩]

theorem abProb_zero : (abProb 0 : ℝ) = 1 / 4 := rfl

theorem abProb_one : (abProb 1 : ℝ) = 3 / 4 := rfl

/-- The mean of an arm of the two-armed Bernoulli bandit is its success probability. -/
theorem bernoulliBandit_mean (p : Fin 2 → unitInterval) (i : Fin 2) :
    (bernoulliBandit p).mean i = p i := by
  change ∫ y, y ∂bernoulliMeasure (1 : ℝ) 0 (p i) = _
  rw [integral_bernoulliMeasure]
  simp

/-- The rewards of the two-armed Bernoulli bandit lie in `[0, 1]`. -/
theorem ae_mem_Icc_bernoulliBandit (p : Fin 2 → unitInterval) (i : Fin 2) :
    ∀ᵐ y ∂(bernoulliBandit p).law i, y ∈ Set.Icc (0 : ℝ) 1 := by
  change ∀ᵐ y ∂bernoulliMeasure (1 : ℝ) 0 (p i), y ∈ Set.Icc (0 : ℝ) 1
  rw [ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem _ measurableSet_Icc.compl (by simp) (by simp)

/-- The mean of `1000` rewards equal to `1` is `1`. -/
theorem empMean_one_thousand : UCB.empMean (fun _ ↦ (1 : ℝ)) 1000 = 1 := by
  norm_num [UCB.empMean]

/-- With `δ = 1/10`, the mean of the first `1000` rewards of the second arm is at distance at
least the confidence radius from `3/4` with probability at most `1/50000000`. -/
example : (UCB.stackLaw (bernoulliBandit abProb)).real
    {x | radius 2 (1 / 10) 1000 ≤ |UCB.empMean (fun m ↦ x m 1) 1000 - 3 / 4|} ≤
      1 / 50000000 := by
  have h := measureReal_radius_le_abs_le (ν := bernoulliBandit abProb)
    (ae_mem_Icc_bernoulliBandit abProb) (δ := 1 / 10) (by norm_num) (by norm_num)
    (s := 1000) (by norm_num) 1
  rw [bernoulliBandit_mean, abProb_one] at h
  exact h.trans_eq (by norm_num)

/-- The event of the previous example contains the stacks whose entries all equal `1`. -/
example : (fun _ _ ↦ (1 : ℝ)) ∈ {x : ℕ → Fin 2 → ℝ |
    radius 2 (1 / 10) 1000 ≤ |UCB.empMean (fun m ↦ x m 1) 1000 - 3 / 4|} := by
  change radius 2 (1 / 10) 1000 ≤ |UCB.empMean (fun _ ↦ (1 : ℝ)) 1000 - 3 / 4|
  rw [empMean_one_thousand, abs_of_pos (show (0 : ℝ) < 1 - 3 / 4 by norm_num)]
  linarith [radius_two_tenth_thousand_lt]

/-- With `δ = 1/10`, the confidence event has probability at least `9/10`. -/
example : 9 / 10 ≤ (UCB.stackLaw (bernoulliBandit abProb)).real
    {x | IsConfidenceEvent (bernoulliBandit abProb) (1 / 10) x} := by
  have h := one_sub_le_measureReal_isConfidenceEvent (ν := bernoulliBandit abProb)
    (ae_mem_Icc_bernoulliBandit abProb) (δ := 1 / 10) (by norm_num)
  linarith

/-- With `δ = 1/10`, the mean of the first `1000` rewards of the first arm is below that of the
second arm with probability at least `9/10`. -/
example : 9 / 10 ≤ (UCB.stackLaw (bernoulliBandit abProb)).real
    {x | UCB.empMean (fun m ↦ x m 0) 1000 < UCB.empMean (fun m ↦ x m 1) 1000} := by
  have h := one_sub_le_measureReal_isConfidenceEvent (ν := bernoulliBandit abProb)
    (ae_mem_Icc_bernoulliBandit abProb) (δ := 1 / 10) (by norm_num)
  have hsub : {x | IsConfidenceEvent (bernoulliBandit abProb) (1 / 10) x} ⊆
      {x | UCB.empMean (fun m ↦ x m 0) 1000 < UCB.empMean (fun m ↦ x m 1) 1000} := by
    intro x hx
    have hx' : IsConfidenceEvent (bernoulliBandit abProb) (1 / 10) x := hx
    have h0 := hx' 1000 (by norm_num) 0
    have h1 := hx' 1000 (by norm_num) 1
    rw [bernoulliBandit_mean, abProb_zero, abs_lt] at h0
    rw [bernoulliBandit_mean, abProb_one, abs_lt] at h1
    have hr := radius_two_tenth_thousand_lt
    change UCB.empMean (fun m ↦ x m 0) 1000 < UCB.empMean (fun m ↦ x m 1) 1000
    linarith [h0.2, h1.1]
  have hmono := measureReal_mono (μ := UCB.stackLaw (bernoulliBandit abProb)) hsub
    (measure_ne_top _ _)
  linarith

/-- With `δ = 1/10`, the confidence event fails with probability at most `1/10`. -/
example : (UCB.stackLaw (bernoulliBandit abProb)).real
    {x | IsConfidenceEvent (bernoulliBandit abProb) (1 / 10) x}ᶜ ≤ 1 / 10 := by
  have h := one_sub_le_measureReal_isConfidenceEvent (ν := bernoulliBandit abProb)
    (ae_mem_Icc_bernoulliBandit abProb) (δ := 1 / 10) (by norm_num)
  rw [measureReal_compl (measurableSet_isConfidenceEvent (bernoulliBandit abProb) (1 / 10)),
    probReal_univ]
  linarith

/-- With `δ = 1/10`, the confidence event fails at the stacks whose entries all equal `1`: the
mean of the first `1000` rewards of the first arm is then `1`, at distance `3/4` from `1/4`. -/
example : ¬ IsConfidenceEvent (bernoulliBandit abProb) (1 / 10) (fun _ _ ↦ 1) := by
  intro h
  have h0 : |UCB.empMean (fun _ ↦ (1 : ℝ)) 1000 - (bernoulliBandit abProb).mean 0| <
      radius 2 (1 / 10) 1000 := h 1000 (by norm_num) 0
  rw [empMean_one_thousand, bernoulliBandit_mean, abProb_zero, abs_lt] at h0
  linarith [h0.2, radius_two_tenth_thousand_lt]

end CSLibExtTest.MachineLearning.SuccessiveElimination
