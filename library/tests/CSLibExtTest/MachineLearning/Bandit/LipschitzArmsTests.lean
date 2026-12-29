/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.LipschitzArms
import CSLibExt.MachineLearning.Bandit.ThompsonSamplingPosterior
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for bandits with a Lipschitz mean on the unit interval

* For `L = 1` and `n = 1000` the grid of the upper bound has `⌈(1000 / log 1000)^{1/3}⌉ = 6`
  cells, and the lower bound is `1000^{2/3} / 48 = 25/12`.
* For the mean `f(x) = x` and Bernoulli rewards the hypotheses of the upper bound hold with `L = 1`.
* For a constant function every round has gap `0`, so the regret of the upper bound vanishes
  identically, and the theorem applies with `L = 1`.
-/

namespace CSLibExtTest.MachineLearning.Bandit.LipschitzArms

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit Cslib.MachineLearning.UCB
open Cslib.MachineLearning.OptimisticOptimization
open scoped NNReal

/-- For `L = 1` and `n = 1000` the grid has `6` cells. -/
example : ⌈((1 : ℝ) ^ 2 * ((1000 : ℕ) : ℝ) / Real.log ((1000 : ℕ) : ℝ)) ^ (1 / 3 : ℝ)⌉₊ = 6 := by
  have hl0 : 5 < Real.log 1000 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h := Real.exp_one_lt_d9
    calc Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 1000 := by
        have : Real.exp 1 ^ 5 < 2.7182818286 ^ 5 :=
          pow_lt_pow_left₀ h (Real.exp_pos 1).le (by norm_num)
        linarith [show (2.7182818286 : ℝ) ^ 5 < 1000 by norm_num]
  have hl1 : Real.log 1000 < 8 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.exp_one_gt_d9
    calc (1000 : ℝ) < 2.7182818283 ^ 8 := by norm_num
      _ < Real.exp 1 ^ 8 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
      _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
  set x := ((1 : ℝ) ^ 2 * ((1000 : ℕ) : ℝ) / Real.log ((1000 : ℕ) : ℝ)) ^ (1 / 3 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos (by push_cast; positivity) _
  have hx3 : x ^ 3 = 1000 / Real.log 1000 := by
    rw [hx, ← Real.rpow_mul_natCast (by push_cast; positivity)]; norm_num
  have h5 : 5 < x := by
    by_contra h
    push Not at h
    have : x ^ 3 ≤ 5 ^ 3 := by gcongr
    rw [hx3, div_le_iff₀ (by linarith)] at this
    linarith
  have h6 : x ≤ 6 := by
    by_contra h
    push Not at h
    have : 6 ^ 3 < x ^ 3 := by gcongr
    rw [hx3, lt_div_iff₀ (by linarith)] at this
    linarith
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num
  exact ⟨h5, h6⟩

/-- For `L = 1` and `n = 1000` the lower bound is `25/12`: every strategy has expected
pseudo-regret at least `25/12` on some `1`-Lipschitz Bernoulli bandit on `[0, 1]`. -/
example (π : Strategy unitInterval) :
    ∃ (f : unitInterval → unitInterval) (ν : NoisyEvaluations unitInterval),
      (∀ x, ν x = bernoulliMeasure 1 0 (f x)) ∧
      (∀ x y, |(f x : ℝ) - f y| ≤ |(x : ℝ) - y|) ∧
      25 / 12 ≤ ∫ h, pseudoRegret ν 1000 h ∂interaction ν π 1000 := by
  obtain ⟨f, ν, hν, -, hf, -, -, hR⟩ :=
    exists_lipschitz_pseudoRegret_ge one_pos (n := 1000) (by norm_num) (by norm_num) π
  refine ⟨f, ν, hν, fun x y ↦ by simpa using hf x y, le_trans (le_of_eq ?_) hR⟩
  rw [Real.one_rpow, one_mul, show ((1000 : ℕ) : ℝ) = (10 : ℝ) ^ (3 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num

-- The condition of the upper bound on `n` holds for `L = 1`.
theorem log_le_one_sq_mul {n : ℕ} (hn : 3 ≤ n) : Real.log n ≤ 1 ^ 2 * (n : ℝ) := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast (by omega : 0 < n))
  linarith

-- Bernoulli rewards are `1`-sub-Gaussian around their mean.
theorem hasSubgaussianMGF_bernoulli {K : ℕ} (p : Fin K → unitInterval) (i : Fin K) :
    HasSubgaussianMGF (fun r ↦ r - (bernoulliEnvironment (fun j ↦ (p j : ℝ))).mean i) 1
      ((bernoulliEnvironment (fun j ↦ (p j : ℝ))).law i) := by
  have hae : ∀ᵐ r ∂(bernoulliEnvironment (fun j ↦ (p j : ℝ))).law i, r ∈ Set.Icc (0 : ℝ) 1 := by
    rw [bernoulliEnvironment_law_eq_map_binomial,
      ae_map_iff (measurable_of_countable _).aemeasurable
        (p := fun r : ℝ ↦ r ∈ Set.Icc (0 : ℝ) 1) measurableSet_Icc]
    filter_upwards [ae_le_of_hasLaw_binomial (n := 1) (p := p i) HasLaw.id] with b hb
    exact ⟨Nat.cast_nonneg b, by exact_mod_cast hb⟩
  have h := hasSubgaussianMGF_of_mem_Icc (X := fun r : ℝ ↦ r) aemeasurable_id hae
  refine ⟨h.integrable_exp_mul, fun t ↦ (h.mgf_le t).trans (Real.exp_le_exp.2 ?_)⟩
  have hc : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
    rw [show ‖(1 : ℝ) - 0‖₊ = 1 by simp, NNReal.coe_le_coe, ← NNReal.coe_le_coe]
    norm_num
  nlinarith [sq_nonneg t]

/-- The hypotheses of the upper bound can be met: for the mean `f(x) = x`, with `L = 1`, Bernoulli
rewards of means `c_i` satisfy them, and UCB on the grid has regret at most
`18 n^{2/3} (log n)^{1/3}` against the best point `1`. -/
example {n : ℕ} (hn : 3 ≤ n) :
    ∃ (K : ℕ) (_ : NeZero K) (ν : StochasticBandit K),
      (∀ i : Fin K, ν.mean i = (2 * i + 1) / (2 * K)) ∧
      ∫ h, ∑ t, (1 - (2 * ((h t).1 : ℝ) + 1) / (2 * K))
          ∂canonicalLaw ν (ucb (1 / (n : ℝ) ^ 2)) n ≤
        18 * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log n ^ (1 / 3 : ℝ) := by
  set K := ⌈(1 ^ 2 * n / Real.log n) ^ (1 / 3 : ℝ)⌉₊ with hK
  have hc : ∀ i : Fin K, ((2 * (i : ℝ) + 1) / (2 * K) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    have hK0 : (0 : ℝ) < K := by exact_mod_cast i.pos
    have hi : (i : ℝ) + 1 ≤ K := by exact_mod_cast i.2
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  set p : Fin K → unitInterval := fun i ↦ ⟨_, hc i⟩
  have hmean : ∀ i : Fin K, (bernoulliEnvironment (fun j ↦ (p j : ℝ))).mean i =
      (2 * i + 1) / (2 * K) := fun i ↦ bernoulliEnvironment_mean p i
  obtain ⟨h, h'⟩ := ucb_grid_regret_le one_pos hn (log_le_one_sq_mul hn) hK (f := fun x ↦ x)
    (fun x _ y _ ↦ by simp) (fun _ hx ↦ hx) _ hmean (hasSubgaussianMGF_bernoulli p)
  refine ⟨K, h, _, hmean, ?_⟩
  have hsup : (⨆ x : Set.Icc (0 : ℝ) 1, (x : ℝ)) = 1 :=
    le_antisymm (ciSup_le fun x ↦ x.2.2)
      (le_ciSup (f := fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ))
        ⟨1, by rintro _ ⟨x, rfl⟩; exact x.2.2⟩ ⟨1, by norm_num⟩)
  have h2 := h'.2
  rw [hsup, Real.one_rpow, mul_one] at h2
  exact h2

/-- For a constant function the regret of every round of UCB on the grid is `0`. -/
example {n K : ℕ} (c : ℝ) (h : History K n) :
    ∑ t, ((⨆ x : Set.Icc (0 : ℝ) 1, (fun _ : ℝ ↦ c) x) -
      (fun _ : ℝ ↦ c) ((2 * ((h t).1 : ℝ) + 1) / (2 * K))) = 0 := by
  simp [ciSup_const]

/-- The upper bound applies to a constant function in `[0, 1]`, with `L = 1`. -/
example {n K : ℕ} (hn : 3 ≤ n) (hK : K = ⌈(1 ^ 2 * n / Real.log n) ^ (1 / 3 : ℝ)⌉₊)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (ν : StochasticBandit K) (hmean : ∀ i, ν.mean i = c)
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) 1 (ν.law i)) :
    ∃ _ : NeZero K,
      ∫ h, ∑ t, ((⨆ x : Set.Icc (0 : ℝ) 1, (fun _ : ℝ ↦ c) x) -
          (fun _ : ℝ ↦ c) ((2 * ((h t).1 : ℝ) + 1) / (2 * K)))
          ∂canonicalLaw ν (ucb (1 / (n : ℝ) ^ 2)) n ≤
        18 * 1 ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log n ^ (1 / 3 : ℝ) := by
  obtain ⟨h, h'⟩ := ucb_grid_regret_le one_pos hn (log_le_one_sq_mul hn) hK (f := fun _ ↦ c)
    (fun x _ y _ ↦ by simp) (fun _ _ ↦ hc) ν (fun i ↦ hmean i) hν
  exact ⟨h, h'.2⟩

end CSLibExtTest.MachineLearning.Bandit.LipschitzArms
