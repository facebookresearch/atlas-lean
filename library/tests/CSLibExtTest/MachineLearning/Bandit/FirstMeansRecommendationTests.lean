/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.FirstMeansRecommendation

/-!
# Tests for the simple regret of uniform allocation with the empirical best arm

* A rule that picks, by choice, an arm whose first $\lfloor n/K \rfloor$ rewards have the largest
  mean satisfies the bound for every bandit with rewards in $[0, 1]$ and every $n$.

The example assumes rewards in $[0, 1]$.
-/

namespace CSLibExtTest.MachineLearning.Bandit.FirstMeansRecommendationTests

open MeasureTheory Cslib.MachineLearning.Bandit

-- An arm of largest mean of the first `⌊n/k⌋` rewards, chosen by `Classical.choose`.
private noncomputable def best {k : ℕ} [NeZero k] (n : ℕ) (h : History k n) : Fin k :=
  (Finset.univ.exists_max_image (fun c ↦ histMean h (n / k) c) Finset.univ_nonempty).choose

-- The chosen arm has the largest mean.
private theorem isMaxOn_best {k : ℕ} [NeZero k] (n : ℕ) (h : History k n) :
    IsMaxOn (fun c ↦ histMean h (n / k) c) Set.univ (best n h) :=
  isMaxOn_univ_iff.2 fun d ↦
    (Finset.univ.exists_max_image (fun c ↦ histMean h (n / k) c)
      Finset.univ_nonempty).choose_spec.2 d (Finset.mem_univ d)

/-- A rule chosen by `Classical.choose`, for every bandit with rewards in $[0, 1]$. -/
example {k : ℕ} [NeZero k] {ν : StochasticBandit k} (hν : ∀ c, ∀ᵐ r ∂ν.law c, r ∈ Set.Icc 0 1)
    (n : ℕ) :
    ∫ h, ν.maxMean - ν.mean (best n h) ∂canonicalLaw ν uniformPolicy n ≤
      ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < ν.maxMean - ν.mean c),
        (ν.maxMean - ν.mean c) * Real.exp (-(ν.maxMean - ν.mean c) ^ 2 * (n / k : ℕ)) :=
  integral_gap_firstMeansRecommendation_le hν isMaxOn_best n

end CSLibExtTest.MachineLearning.Bandit.FirstMeansRecommendationTests
