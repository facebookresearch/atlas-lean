/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.BatchedElimination
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tests for batched elimination

* Sample sizes: for $N = 256$ the first three sample sizes are $\sqrt N = 16$, $N^{3/4} = 64$ and
  $N^{7/8} = 128$.
* One arm: all $n$ rounds play it and the regret is $0$.
* Regret with $\log \log n$ batches: the regret bound for $M = \lceil \log_2 \log_2 n \rceil$.
-/

open Finset MeasureTheory Cslib.MachineLearning Cslib.MachineLearning.Bandit
  Cslib.MachineLearning.Bandit.BatchedElimination

namespace CSLibExtTest.MachineLearning.Bandit.BatchedElimination

/-- **Sample sizes for $N = 256$.** The sample sizes after the first three batches are
$\lceil 256^{1/2} \rceil = 16$, $\lceil 256^{3/4} \rceil = 64$ and
$\lceil 256^{7/8} \rceil = 128$. -/
theorem sample_sizes_256 :
    sampleSize 256 1 = 16 ∧ sampleSize 256 2 = 64 ∧ sampleSize 256 3 = 128 := by
  have h : ∀ j : ℕ, ((256 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ) ^ j) =
      (2 : ℝ) ^ (8 * (1 - (1 / 2 : ℝ) ^ j)) := fun j => by
    rw [Real.rpow_mul (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sampleSize, h] <;> norm_num

/-- **One arm.** With a single arm with rewards in $[0, 1]$, all $n$ rounds play it and the
expected regret is $0$. -/
theorem one_arm (ν : StochasticBandit 1) (hν : ∀ i, ∀ᵐ y ∂ν.law i, y ∈ Set.Icc (0 : ℝ) 1)
    {n M : ℕ} (hn : 2 ≤ n) (hlog : Real.logb 2 ((n / 1 : ℕ) : ℝ) ≤ 2 ^ M)
    (x : ℕ → Fin 1 → ℝ) :
    plays n M x 0 = n ∧
      ∑ i, (ν.maxMean - ν.mean i) * ∫ y, (plays n M y i : ℝ) ∂UCB.stackLaw ν = 0 := by
  obtain ⟨-, -, hsum, -⟩ :=
    batched_elimination_regret ν hν (by omega : 1 ≤ n) hn hlog
  refine ⟨by simpa using hsum x, ?_⟩
  have hmax : ν.maxMean = ν.mean 0 := by simp [StochasticBandit.maxMean]
  simp [hmax]

/-- **Regret with $\log \log n$ batches.** For $K \ge 1$ arms with rewards in $[0, 1]$, a horizon
$n \ge \max(K, 2)$ and $M = \lceil \log_2 \log_2 n \rceil$ batches, the expected regret of
batched elimination is at most $8 M \sqrt{K n \log(K n)} + 2\sqrt{K n} + 2$. -/
theorem loglog_regret {K : ℕ} [NeZero K] (ν : StochasticBandit K)
    (hν : ∀ i, ∀ᵐ y ∂ν.law i, y ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hKn : K ≤ n) (hn : 2 ≤ n) :
    let M := ⌈Real.logb 2 (Real.logb 2 n)⌉₊
    ∑ i, (ν.maxMean - ν.mean i) * ∫ x, (plays n M x i : ℝ) ∂UCB.stackLaw ν ≤
      8 * M * √(K * n * Real.log (K * n)) + 2 * √(K * n) + 2 :=
  (batched_elimination_regret ν hν hKn hn (logb_div_le_two_pow_ceil hn)).2.2.2.2.1

end CSLibExtTest.MachineLearning.Bandit.BatchedElimination
