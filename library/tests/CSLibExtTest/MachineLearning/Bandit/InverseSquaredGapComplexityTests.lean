/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.InverseSquaredGapComplexity
import CSLibExtTest.MachineLearning.Bandit.CanonicalModelTests

/-!
# Tests for the inverse-squared-gap complexity

The bandits below have point-mass rewards, from the fixture of the canonical bandit model tests,
so that the mean of each arm is the point it pays.

* Three arms paying $3/4$, $1/2$ and $1/4$, the first as reference: the gaps are $1/4$, $1/4$ and
  $1/2$, the gap of the reference arm being that of the second arm, all positive, and $H_1 = 36$.
* Two arms paying $1/4$ and $3/4$: with the better arm as reference, $H_1 = 2/(1/2)^2 = 8$; with
  the worse arm as reference, both gaps are $0$ and $H_1 = 0$.
* Two arms paying $-1$ and $2$, with the arm paying $2$ as reference: no range is assumed for the
  rewards, and $H_1 = 2/9$. With the arm paying $-1$ as reference, $H_1$ would be $0$.
* Ties and a single arm: two arms with equal means, or one arm, have a zero gap and $H_1 = 0$, so
  that the gaps are not all positive.
-/

namespace CSLibExtTest.MachineLearning.Bandit.InverseSquaredGapComplexityTests

open Finset Cslib.MachineLearning.Bandit Cslib.MachineLearning.Bandit.BestArmIdentification
open CSLibExtTest.MachineLearning.Bandit

private theorem mean_dirac {k : ℕ} (c : Fin k → ℝ) (i : Fin k) : (diracBandit c).mean i = c i := by
  simp [StochasticBandit.mean, diracBandit]

private theorem maxMean_dirac_of_forall_le {k : ℕ} [NeZero k] (c : Fin k → ℝ) (b : Fin k)
    (hb : ∀ i, c i ≤ c b) : (diracBandit c).maxMean = c b :=
  le_antisymm (sup'_le _ _ fun i _ ↦ by rw [mean_dirac]; exact hb i)
    (by simpa [mean_dirac] using (diracBandit c).mean_le_maxMean b)

/-! ## Three arms with a unique best arm -/

/-- Three arms paying `3/4`, `1/2` and `1/4`. -/
noncomputable abbrev three : StochasticBandit 3 := diracBandit ![3 / 4, 1 / 2, 1 / 4]

private theorem three_le (i : Fin 3) : three.mean i ≤ three.mean 0 := by
  fin_cases i <;> simp [mean_dirac] <;> norm_num

private theorem three_maxMean : three.maxMean = 3 / 4 := by
  rw [maxMean_dirac_of_forall_le _ 0 fun i ↦ by simpa [mean_dirac] using three_le i]
  simp

private theorem three_best : ∀ i ≠ (0 : Fin 3), three.mean i < three.mean 0 := by
  intro i hi
  fin_cases i <;> simp_all [mean_dirac] <;> norm_num

/-- The gap of the reference arm is the gap of the second arm, the best of the others: `1/4`. -/
theorem minGap_three : minGap three 0 = 1 / 4 := by
  rw [minGap_eq_gap_of_forall_mean_le three (j := 1) (by decide) fun i hi ↦ ?_,
    gap_of_ne three (by decide), three_maxMean, mean_dirac]
  · norm_num
  · fin_cases i <;> revert hi <;> norm_num [mean_dirac]

/-- The gap of the reference arm is the least gap of the other arms. -/
example : IsLeast (gap three 0 '' {0}ᶜ) (1 / 4) :=
  minGap_three ▸ isLeast_minGap three 0 (by norm_num)

/-- The gap of the third arm is its distance in mean to the best arm, `3/4 - 1/4`. -/
example : gap three 0 2 = 1 / 2 := by
  rw [gap_eq_mean_sub_mean three 0 three_le (by decide), mean_dirac, mean_dirac]
  norm_num

/-- All the gaps are positive: there are at least two arms and the best arm is unique. -/
example : ∀ i, 0 < gap three 0 i :=
  (forall_gap_pos_iff three 0).2 ⟨by norm_num, three_best⟩

/-- `H₁ = 1/(1/4)² + 1/(1/4)² + 1/(1/2)² = 36`. -/
example : invSqGapComplexity three 0 = 36 := by
  rw [invSqGapComplexity, Fin.sum_univ_three, gap_self, minGap_three,
    gap_of_ne three (by decide), gap_of_ne three (by decide), three_maxMean, mean_dirac,
    mean_dirac]
  norm_num

/-- The decomposition of `H₁` into the term of the reference arm and those of the others. -/
example : invSqGapComplexity three 0 = 1 / (1 / 4) ^ 2 + (1 / (1 / 4) ^ 2 + 1 / (1 / 2) ^ 2) := by
  rw [invSqGapComplexity_eq_add_sum, minGap_three,
    show univ.erase (0 : Fin 3) = {1, 2} by decide, sum_pair (by decide), three_maxMean,
    mean_dirac, mean_dirac]
  norm_num

example : 0 < invSqGapComplexity three 0 :=
  invSqGapComplexity_pos three 0 (by norm_num) three_best

/-! ## Two arms -/

/-- Two arms paying `1/4` and `3/4`. -/
noncomputable abbrev two : StochasticBandit 2 := diracBandit ![1 / 4, 3 / 4]

private theorem two_le (i : Fin 2) : two.mean i ≤ two.mean 1 := by
  fin_cases i <;> norm_num [mean_dirac]

/-- With the better arm as reference, `H₁ = 2/(1/4 - 3/4)² = 8`. -/
example : invSqGapComplexity two 1 = 8 := by
  rw [invSqGapComplexity_fin_two two two_le, mean_dirac, mean_dirac]
  norm_num

/-- With the worse arm as reference, the gap of the better arm is `0`, so is the smallest gap of
the arms other than the reference arm, and `H₁ = 0`. -/
example : minGap two 0 = 0 ∧ invSqGapComplexity two 0 = 0 := by
  have hmax : two.maxMean = 3 / 4 := by
    rw [maxMean_dirac_of_forall_le _ 1 fun i ↦ by simpa [mean_dirac] using two_le i]
    simp
  have hmin : minGap two 0 = 0 := by
    rw [minGap_eq_gap_of_forall_mean_le two (j := 1) (by decide) fun i hi ↦ ?_,
      gap_of_ne two (by decide), hmax, mean_dirac]
    · norm_num
    · fin_cases i <;> simp_all
  refine ⟨hmin, ?_⟩
  rw [invSqGapComplexity, Fin.sum_univ_two, gap_self, hmin, gap_of_ne two (by decide), hmax,
    mean_dirac]
  norm_num

/-- With the worse arm as reference, the gaps are not all positive. -/
example : ¬ ∀ i, 0 < gap two 0 i := by
  rw [forall_gap_pos_iff]
  rintro ⟨-, h⟩
  have := h 1 (by decide)
  simp [mean_dirac] at this
  norm_num at this

/-- No range is assumed for the rewards: two arms paying `-1` and `2`, with the arm paying `2` as
reference, have `H₁ = 2/9`. With the arm paying `-1` as reference, `H₁` would be `0`. -/
example : invSqGapComplexity (diracBandit ![-1, 2]) 1 = 2 / 9 := by
  rw [invSqGapComplexity_fin_two _ fun i ↦ ?_, mean_dirac, mean_dirac]
  · norm_num
  · fin_cases i <;> norm_num [mean_dirac]

/-! ## Ties and a single arm -/

/-- Two arms with equal means: the gaps are `0`, and so is `H₁`. -/
example (b : Fin 2) : invSqGapComplexity (diracBandit ![1, 1]) b = 0 := by
  rw [invSqGapComplexity_fin_two _ fun i ↦ ?_, mean_dirac, mean_dirac]
  · norm_num
  · fin_cases i <;> fin_cases b <;> simp [mean_dirac]

/-- With tied best arms the gaps are not all positive, whichever arm is the reference. -/
example (b : Fin 2) : ¬ ∀ i, 0 < gap (diracBandit ![1, 1]) b i := by
  rw [forall_gap_pos_iff]
  rintro ⟨-, h⟩
  have hb : ∃ i, i ≠ b := ⟨b + 1, by fin_cases b <;> decide⟩
  obtain ⟨i, hi⟩ := hb
  have := h i hi
  fin_cases i <;> fin_cases b <;> simp [mean_dirac] at this

/-- A single arm: the smallest gap over no other arm is `0`, and so is `H₁`. -/
example (c : ℝ) :
    minGap (diracBandit ![c]) 0 = 0 ∧ invSqGapComplexity (diracBandit ![c]) 0 = 0 := by
  have hmin : minGap (diracBandit ![c]) 0 = 0 := by
    rw [minGap, dite_eq_right]
    rintro ⟨i, hi⟩
    exact (mem_erase.1 hi).1 (Subsingleton.elim i 0)
  refine ⟨hmin, ?_⟩
  rw [invSqGapComplexity, Fin.sum_univ_one, gap_self, hmin]
  norm_num

/-- A single arm has a zero gap, so the gaps are not all positive. -/
example (c : ℝ) : ¬ ∀ i, 0 < gap (diracBandit ![c]) 0 i := by
  rw [forall_gap_pos_iff]
  omega

end CSLibExtTest.MachineLearning.Bandit.InverseSquaredGapComplexityTests
