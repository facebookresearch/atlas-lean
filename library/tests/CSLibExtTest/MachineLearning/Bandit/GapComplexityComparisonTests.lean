/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.GapComplexityComparison
import CSLibExtTest.MachineLearning.Bandit.CanonicalModelTests

/-!
# Tests for the comparison of the two gap complexities

The bandits below have point-mass rewards, from the fixture of the canonical bandit model tests,
so that the mean of each arm is the point it pays.

* The normalizer: $\overline{\log}(2) = 1$ and $\overline{\log}(3) = 4/3$.
* Three arms paying $3/4$, $1/2$ and $1/4$, in this order:
  $H_2 \le H_1 \le \overline{\log}(3)\, H_2$, with $\overline{\log}(3) = 4/3$.
* Two arms with a unique best arm: $\overline{\log}(2) = 1$, so the comparison gives $H_1 = H_2$.

The last example assumes the unique best arm, $c_1 < c_0$; every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.Bandit.GapComplexityComparisonTests

open Finset Cslib.MachineLearning.Bandit Cslib.MachineLearning.Bandit.BestArmIdentification
open Cslib.MachineLearning.Bandit.SuccessiveRejects CSLibExtTest.MachineLearning.Bandit

-- The mean of an arm of a point-mass bandit is the point it pays.
private theorem mean_dirac {k : ℕ} (c : Fin k → ℝ) (a : Fin k) : (diracBandit c).mean a = c a := by
  simp [StochasticBandit.mean, diracBandit]

/-- The normalizer of two arms is $1$, and that of three arms is $4/3$. -/
example : normalizer 2 = 1 ∧ normalizer 3 = 4 / 3 := by
  constructor <;> norm_num [normalizer, sum_range_succ]

-- Three arms paying `3/4`, `1/2` and `1/4`.
private noncomputable abbrev three : StochasticBandit 3 := diracBandit ![3 / 4, 1 / 2, 1 / 4]

/-- With the arms in their order, $H_2 \le H_1 \le (4/3) H_2$. -/
example : gapComplexity three (Equiv.refl _) ≤ invSqGapComplexity three 0 ∧
    invSqGapComplexity three 0 ≤ 4 / 3 * gapComplexity three (Equiv.refl _) := by
  have h := gapComplexity_comparison (by norm_num) three (Equiv.refl _)
    (fun p q hpq => by
      fin_cases p <;> fin_cases q <;> simp_all [mean_dirac, Fin.le_def] <;> norm_num)
    (by simp [mean_dirac]; norm_num)
  have hn : normalizer 3 = 4 / 3 := by norm_num [normalizer, sum_range_succ]
  rw [hn] at h
  exact ⟨h.1, h.2.1⟩

/-- For two arms with a unique best arm, $H_1 = H_2$. -/
example (c : Fin 2 → ℝ) (hc : c 1 < c 0) :
    invSqGapComplexity (diracBandit c) 0 = gapComplexity (diracBandit c) (Equiv.refl _) := by
  have h := gapComplexity_comparison (by norm_num) (diracBandit c) (Equiv.refl _)
    (fun p q hpq => by
      fin_cases p <;> fin_cases q <;> simp_all [mean_dirac]
      linarith)
    (by simpa [mean_dirac] using hc)
  have hn : normalizer 2 = 1 := by norm_num [normalizer]
  rw [hn, one_mul] at h
  exact le_antisymm h.2.1 h.1

end CSLibExtTest.MachineLearning.Bandit.GapComplexityComparisonTests
