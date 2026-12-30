/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.OnePeak
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Finding the best arm when the means have one peak: tests

* One arm: bisection returns it at once.
* Two arms with the peak at the right end; five arms with the peak inside and at the left end:
  bisection with the true means returns the peak.
* Three Bernoulli arms with success probabilities `1/4, 3/4, 1/2` and `64` samples per comparison:
  the error probability is at most `1/10`.
* Three arms with the means `1, 0, 1/2`: bisection returns the third arm.
-/

public section

namespace CSLibExtTest.MachineLearning.Bandit.OnePeakTests

open MeasureTheory ProbabilityTheory Cslib.MachineLearning Cslib.MachineLearning.Bandit
  Cslib.MachineLearning.Bandit.OnePeak

-- One arm: no comparison, and the interval is `[0, 0]`.
example (μ : Fin 1 → ℝ) : bisect 1 (meanRight μ) (Nat.clog 2 1) = (0, 0) :=
  (bisect_meanRight μ 0 one_pos fun i hi ↦ absurd hi (by omega)).2

-- Two arms, the peak at the right end.
example : bisect 2 (meanRight (![0, 1] : Fin 2 → ℝ)) (Nat.clog 2 2) = (1, 1) := by
  refine (bisect_meanRight _ 1 one_pos fun i hi ↦ ?_).2
  have hi' : i < 1 := by omega
  interval_cases i
  norm_num [Fin.ofNat]

-- Five arms, the peak inside.
example : bisect 5 (meanRight (![0, 1, 3, 2, 1] : Fin 5 → ℝ)) (Nat.clog 2 5) = (2, 2) := by
  refine (bisect_meanRight _ 2 one_pos fun i hi ↦ ?_).2
  have hi' : i < 4 := by omega
  interval_cases i <;> norm_num [Fin.ofNat]

-- Five arms, the peak at the left end.
example : bisect 5 (meanRight (![4, 3, 2, 1, 0] : Fin 5 → ℝ)) (Nat.clog 2 5) = (0, 0) := by
  refine (bisect_meanRight _ 0 one_pos fun i hi ↦ ?_).2
  have hi' : i < 4 := by omega
  interval_cases i <;> norm_num [Fin.ofNat]

-- The success probabilities `1/4, 3/4, 1/2`.
private noncomputable def q : Fin 3 → unitInterval :=
  ![⟨1 / 4, by norm_num, by norm_num⟩, ⟨3 / 4, by norm_num, by norm_num⟩,
    ⟨1 / 2, by norm_num, by norm_num⟩]

-- The Bernoulli bandit paying `1` with probability `q a` and `0` otherwise.
private noncomputable def ν : StochasticBandit 3 where
  law a := bernoulliMeasure 1 0 (q a)
  isProbabilityMeasure_law _ := inferInstance

-- The means are the success probabilities.
private theorem mean_ν (a : Fin 3) : ν.mean a = q a := by
  simp [StochasticBandit.mean, ν, integral_bernoulliMeasure]

-- The rewards lie in `[0, 1]`.
private theorem ae_mem_Icc (a : Fin 3) : ∀ᵐ y ∂ν.law a, y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem (q a) measurableSet_Icc.compl (by norm_num)
    (by norm_num)

-- The error probability with `64` samples per comparison is at most `1/10`.
example : (UCB.stackLaw ν).real {X | (bisect 3 (sampleRight X 64) (Nat.clog 2 3)).1 ≠ 1} ≤
    1 / 10 := by
  have hpeak : HasPeak ν.mean 1 (1 / 4) := by
    intro i hi
    have hi' : i < 2 := by omega
    interval_cases i <;> norm_num [mean_ν, q, Fin.ofNat]
  refine measureReal_bisect_sampleRight_ne_le_of_le (s := 64) (δ := 1 / 10) ν ae_mem_Icc 1
    (by norm_num) hpeak (by norm_num) (by norm_num) ?_
  have hc : Nat.clog 2 3 = 2 := by decide
  rw [hc]
  have he : Real.log 20 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := Real.exp_one_gt_d9
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) h.le 4]
  norm_num
  linarith

-- Two peaks: the means `1, 0, 1/2` lead to the third arm.
example : bisect 3 (meanRight (![1, 0, 1 / 2] : Fin 3 → ℝ)) (Nat.clog 2 3) = (2, 2) :=
  bisect_meanRight_two_peaks.1

end CSLibExtTest.MachineLearning.Bandit.OnePeakTests
