/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.MeanVarianceElimination
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Tests for mean-variance elimination

* For `ρ = 0` and `n = 8`, the worst-case bound reads `E R_8 ≤ 6 K`.
* A two-armed problem satisfies the hypothesis of the bound for a unique best arm: a point mass at
  `1/2` against a fair coin on `{0, 1}`, with `ρ = 0` and `n = 10⁹`. The bound reads
  `E R_n ≤ 720 (16 log n + 1) / n`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace CSLibExtTest.MachineLearning.Bandit.MeanVarianceElimination

open Cslib.MachineLearning.Bandit

/-- The pseudo-regret of a mean-variance bandit after the history `h` of `n` rounds. -/
noncomputable def mvRegret {K : ℕ} [NeZero K] (ρ : ℝ) (ν : StochasticBandit K) (n : ℕ)
    (h : History K n) : ℝ :=
  (∑ i, (pullCount i h : ℝ) *
      (((∫ x, (x - ν.mean i) ^ 2 ∂ν.law i) - ρ * ν.mean i) -
        univ.inf' univ_nonempty fun j => (∫ x, (x - ν.mean j) ^ 2 ∂ν.law j) - ρ * ν.mean j)) / n +
    2 / (n : ℝ) ^ 2 * ∑ i, ∑ j ∈ univ.erase i,
      (pullCount i h : ℝ) * pullCount j h * (ν.mean i - ν.mean j) ^ 2

/-- For `ρ = 0` and `n = 8`, some deterministic policy has `E R_8 ≤ 6 K` on every bandit with laws
on `[0, 1]`. -/
example (K : ℕ) [NeZero K] :
    ∃ π : Policy K, (∃ f : ∀ t, History K t → Fin K, ∀ t h, π.kernel t h = Measure.dirac (f t h)) ∧
      ∀ ν : StochasticBandit K, (∀ i, ν.law i (Set.Icc 0 1)ᶜ = 0) →
        ∫ h, mvRegret 0 ν 8 h ∂canonicalLaw ν π 8 ≤ 6 * K := by
  obtain ⟨π, hπ, h⟩ := meanVariance_elimination_regret_le K (ρ := 0) le_rfl (n := 8) (by norm_num)
  refine ⟨π, hπ, fun ν hν => (h ν hν).1.trans_eq ?_⟩
  have e : ((8 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 2 := by
    rw [show ((8 : ℕ) : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [e]
  ring

-- The two-armed bandit with a point mass at `1/2` and a fair coin on `{0, 1}`.
private noncomputable def coinBandit : StochasticBandit 2 where
  law i := if i = 0 then Measure.dirac (1 / 2 : ℝ) else bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by
    norm_num, by norm_num⟩
  isProbabilityMeasure_law i := by split_ifs <;> infer_instance

-- The means, the variances and the support of `coinBandit`.
private theorem coinBandit_facts :
    coinBandit.mean 0 = 1 / 2 ∧ coinBandit.mean 1 = 1 / 2 ∧
      ∫ x, (x - coinBandit.mean 0) ^ 2 ∂coinBandit.law 0 = 0 ∧
      ∫ x, (x - coinBandit.mean 1) ^ 2 ∂coinBandit.law 1 = 1 / 4 ∧
      ∀ i, coinBandit.law i (Set.Icc 0 1)ᶜ = 0 := by
  have h0 : coinBandit.law 0 = Measure.dirac (1 / 2 : ℝ) := by simp [coinBandit]
  have h1 : coinBandit.law 1 = bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩ := by
    simp [coinBandit]
  have m0 : coinBandit.mean 0 = 1 / 2 := by
    rw [StochasticBandit.mean, h0, integral_dirac]
  have m1 : coinBandit.mean 1 = 1 / 2 := by
    rw [StochasticBandit.mean, h1, integral_bernoulliMeasure]; norm_num
  refine ⟨m0, m1, ?_, ?_, fun i => ?_⟩
  · rw [m0, h0, integral_dirac]; norm_num
  · rw [m1, h1, integral_bernoulliMeasure]; norm_num
  · fin_cases i
    · change coinBandit.law 0 _ = 0
      rw [h0, Measure.dirac_apply' _ measurableSet_Icc.compl]
      simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_Icc, Pi.one_apply]
      norm_num
    · change coinBandit.law 1 _ = 0
      rw [h1, bernoulliMeasure_apply_of_notMem_of_notMem _ measurableSet_Icc.compl
        (by simp) (by simp)]

-- `log (10⁹) ≤ 90`.
private theorem log_le : Real.log ((10 ^ 9 : ℕ) : ℝ) ≤ 90 := by
  have h := Real.log_le_rpow_div (x := ((10 ^ 9 : ℕ) : ℝ)) (by positivity)
    (show (0 : ℝ) < 1 / 9 by norm_num)
  have e : ((10 ^ 9 : ℕ) : ℝ) ^ (1 / 9 : ℝ) = 10 := by
    rw [show ((10 ^ 9 : ℕ) : ℝ) = 10 ^ (9 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [e] at h
  norm_num at h ⊢
  linarith

/-- For a point mass at `1/2` against a fair coin on `{0, 1}`, with `ρ = 0` and `n = 10⁹`, the point
mass is the unique best arm, with gap `1/4`, and some policy has `E R_n ≤ 720 (16 log n + 1) /
n`. -/
example : ∃ π : Policy 2,
    ∫ h, mvRegret 0 coinBandit (10 ^ 9) h ∂canonicalLaw coinBandit π (10 ^ 9) ≤
      720 * (16 * Real.log ((10 ^ 9 : ℕ) : ℝ) + 1) / ((10 ^ 9 : ℕ) : ℝ) := by
  obtain ⟨m0, m1, v0, v1, hsupp⟩ := coinBandit_facts
  obtain ⟨π, -, h⟩ := meanVariance_elimination_regret_le 2 (ρ := 0) le_rfl (n := 10 ^ 9)
    (by norm_num)
  refine ⟨π, ?_⟩
  have hn : ((10 ^ 9 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = 10 ^ 6 := by
    rw [show ((10 ^ 9 : ℕ) : ℝ) = 10 ^ (9 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hb : ∀ i ≠ (0 : Fin 2), i = 1 := by decide
  have key := (h coinBandit hsupp).2 0 (fun i hi => by
    beta_reduce; rw [hb i hi, v0, v1, m0, m1]; norm_num) (fun i hi => by
    beta_reduce; rw [hb i hi, v0, v1, m0, m1, hn]; have := log_le; norm_num at this ⊢; linarith)
  refine key.trans_eq ?_
  beta_reduce
  rw [show (univ : Finset (Fin 2)).erase 0 = {1} by decide, sum_singleton, v0, v1, m0, m1]
  ring

end CSLibExtTest.MachineLearning.Bandit.MeanVarianceElimination
