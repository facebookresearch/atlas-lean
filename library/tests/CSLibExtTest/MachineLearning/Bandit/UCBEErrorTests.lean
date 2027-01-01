/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.UCBEError
import CSLibExtTest.MachineLearning.Bandit.CanonicalModelTests

/-!
# Tests for the error probability of UCB-E

* UCB-E with least-index ties: for every bandit with rewards in $[0, 1]$ and a unique best arm,
  the bound $2 n K e^{-(n - K)/(18 H_1)}$ holds with $a = \frac{25}{36} (n - K) / H_1$.
* Two arms paying $1$ and $0$: $H_1 = 2$, and for every $n > 2$ the least-index UCB-E with
  $a = \frac{25}{72} (n - 2)$ recommends arm $1$ with probability at most
  $4 n e^{-(n - 2)/36}$.

The first example assumes $K \ge 2$, $n > K$, rewards in $[0, 1]$ and a unique best arm, and
the second $n > 2$; that least-index UCB-E follows UCB-E is proved.
-/

namespace CSLibExtTest.MachineLearning.Bandit.UCBEErrorTests

open MeasureTheory Cslib.MachineLearning.Bandit Cslib.MachineLearning.Bandit.BestArmIdentification
open CSLibExtTest.MachineLearning.Bandit

/-- UCB-E with least-index ties satisfies the bound with the largest admissible parameter. -/
example {k : ℕ} [NeZero k] (hk : 2 ≤ k) {ν : StochasticBandit k}
    (hν : ∀ c, ∀ᵐ r ∂ν.law c, r ∈ Set.Icc 0 1) {b : Fin k} (hb : ∀ c ≠ b, ν.mean c < ν.mean b)
    {n : ℕ} (hn : k < n) :
    (canonicalLaw ν (Cslib.MachineLearning.UCB.ucb
        (Real.exp (-(25 / 36 * (n - k) / invSqGapComplexity ν b / 2)))) n).real
      {h | historyRecommendation n h ≠ b} ≤
      2 * n * k * Real.exp (-((n - k) / (18 * invSqGapComplexity ν b))) :=
  measureReal_recommendation_ne_le_of_eq hk hν hb hn (isUCBE_ucb _)

-- The mean of an arm of a point-mass bandit is the point it pays.
private theorem mean_dirac {k : ℕ} (c : Fin k → ℝ) (a : Fin k) : (diracBandit c).mean a = c a := by
  simp [StochasticBandit.mean, diracBandit]

-- Two arms paying `1` and `0`.
private noncomputable abbrev two : StochasticBandit 2 := diracBandit ![1, 0]

/-- For two arms paying $1$ and $0$, $H_1 = 2$ and the error probability is at most
$4 n e^{-(n - 2)/36}$. -/
example {n : ℕ} (hn : 2 < n) :
    (canonicalLaw two (Cslib.MachineLearning.UCB.ucb
        (Real.exp (-(25 / 36 * (n - 2) / invSqGapComplexity two 0 / 2)))) n).real
      {h | historyRecommendation n h ≠ 0} ≤ 4 * n * Real.exp (-((n - 2) / 36)) := by
  have hmean : ∀ c, two.mean c = ![1, 0] c := mean_dirac _
  have hH : invSqGapComplexity two 0 = 2 := by
    rw [invSqGapComplexity_fin_two two (fun c ↦ by fin_cases c <;> simp [hmean]), hmean, hmean]
    norm_num
  have h := measureReal_recommendation_ne_le_of_eq (ν := two) (b := 0) le_rfl
    (fun c ↦ by fin_cases c <;> simp [two, diracBandit])
    (fun c hc ↦ by fin_cases c <;> simp_all) hn (isUCBE_ucb _)
  rw [hH] at h ⊢
  refine h.trans (le_of_eq ?_)
  push_cast
  ring_nf

end CSLibExtTest.MachineLearning.Bandit.UCBEErrorTests
