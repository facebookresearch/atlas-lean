/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.LocalizedRademacherSubRoot

/-!
# Tests for the sub-root property of localized Rademacher complexities

* For the class of all real functions on $\mathbb{R}$, star-shaped around $0$, the empirical
  localized Rademacher complexity on any sample is sub-root.
* For the class of the functions $\alpha \cos$, $\alpha \in [0, 1]$, and any probability law on
  $\mathbb{R}$, the population localized Rademacher complexity is sub-root.

The second example assumes a probability law; the hypotheses of the theorems used are proved.
-/

namespace CSLibExtTest.MachineLearning.LocalizedRademacherSubRootTests

open MeasureTheory Cslib.MachineLearning.Complexity
open CSLibExt.MachineLearning.GeneralizationBounds (starHull starHull_eq_self_of_convex IsSubRoot)
open scoped NNReal

/-- On every sample $S$ of every size $n$, the empirical localized Rademacher complexity of the
class of all real functions on $\mathbb{R}$ is sub-root. -/
example (n : ℕ) (S : Fin n → ℝ) :
    IsSubRoot fun r : ℝ≥0 ↦
      (empiricalLocalizedRademacher (Set.univ : Set (ℝ → ℝ)) S r).toNNReal :=
  isSubRoot_empiricalLocalizedRademacher _ _
    (starHull_eq_self_of_convex convex_univ (Set.mem_univ 0)) S

/-- For every probability law $P$ on $\mathbb{R}$ and every sample size $n$, the population
localized Rademacher complexity of the class $\{\alpha \cos : \alpha \in [0, 1]\}$ is sub-root. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ) :
    IsSubRoot fun r : ℝ≥0 ↦ (populationLocalizedRademacher P
      (starHull {Real.cos} (Set.singleton_nonempty Real.cos)) n r).toNNReal :=
  isSubRoot_populationLocalizedRademacher_starHull P {Real.cos} (Set.countable_singleton _) _
    (fun g hg ↦ by rw [Set.mem_singleton_iff.1 hg]; exact Real.measurable_cos)
    (b := 1) (fun g hg x ↦ by rw [Set.mem_singleton_iff.1 hg]; exact Real.abs_cos_le_one x) n

end CSLibExtTest.MachineLearning.LocalizedRademacherSubRootTests
