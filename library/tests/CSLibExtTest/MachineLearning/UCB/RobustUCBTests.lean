/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.UCB.RobustUCB

/-!
# Robust UCB tests

* The index of an arm not yet played is `+∞`; after one round in which arm `0` is played, the
  index of arm `0` is finite.
* The value of the index: in the history with arms `1, 0, 1` and rewards `a, b, r`, for the mean
  estimator that returns its first sample plus its level, the index of arm `1` is
  `a + 1/16 + v^{1/(1+ε)} (c log 16 / 2)^{ε/(1+ε)}`.
* With one arm, every policy follows Robust UCB. With two arms, the policy that always plays arm
  `0` does not: after one round in which arm `0` is played, arm `1` has index `+∞`.
-/

namespace CSLibExtTest.MachineLearning.RobustUCB

open MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.Bandit Cslib.MachineLearning.RobustUCB MathlibExt.Probability.Statistics

variable {k : ℕ}

/-! ## The index -/

/-- The index of an arm not yet played is `+∞`. -/
example (est : MeanEstimator) (ε c v : ℝ) (i : Fin k) :
    robustUCBIndex est ε c v (default : History k 0) i = ⊤ := by
  simp [robustUCBIndex, pullCount]

/-- The history of one round in which arm `0` is played with reward `r`. -/
def oneRound [NeZero k] (r : ℝ) : History k 1 := fun _ ↦ (0, r)

/-- After that round, the index of arm `0` is finite. -/
example [NeZero k] (est : MeanEstimator) (ε c v r : ℝ) :
    robustUCBIndex est ε c v (oneRound (k := k) r) 0 ≠ ⊤ := by
  have hc : pullCount 0 (oneRound (k := k) r) ≠ 0 := by simp [pullCount, oneRound]
  unfold robustUCBIndex
  split_ifs with h
  · exact absurd h hc
  · exact EReal.coe_ne_top _

/-- The history of three rounds with arms `1, 0, 1` and rewards `a, b, c`. -/
def threeRounds (a b c : ℝ) : History 2 3 := ![(1, a), (0, b), (1, c)]

/-- Arm `1` is played twice in it. -/
theorem pullCount_threeRounds (a b c : ℝ) : pullCount 1 (threeRounds a b c) = 2 := by
  rw [pullCount_eq_sum, Fin.sum_univ_three]
  simp [threeRounds]

/-- The mean estimator that returns its first sample plus its level. -/
def firstPlusLevel : MeanEstimator where
  estimate n δ x := x ⟨0, n.pos⟩ + δ.1
  measurable_estimate _ _ := (measurable_pi_apply _).add_const _

/-- After the rounds with arms `1, 0, 1` and rewards `a, b, r`, arm `1` has the samples `a, r`,
the level `(3 + 1)⁻² = 1/16` and `log ((3 + 1)²) = log 16`. -/
example (ε c v a b r : ℝ) :
    robustUCBIndex firstPlusLevel ε c v (threeRounds a b r) 1 =
      ((a + 1 / 16 + v ^ (1 / (1 + ε)) * (c * Real.log 16 / 2) ^ (ε / (1 + ε)) : ℝ) : EReal) := by
  have hc : pullCount 1 (threeRounds a b r) ≠ 0 := by rw [pullCount_threeRounds]; omega
  have hfirst : nthReward 1 (threeRounds a b r) 0 = a := by
    have hz : ∀ x : History 2 0, pullCount 1 x = 0 := fun x ↦ Nat.le_zero.mp (pullCount_le 1 x)
    have hp2 : pullCount 1 (Fin.take 2 (by norm_num) (threeRounds a b r)) = 1 := by
      rw [pullCount_eq_sum, Fin.sum_univ_two]
      simp [threeRounds, Fin.take]
    simp only [threeRounds, Fin.take_eq_init] at hp2
    rw [nthReward, Fin.sum_univ_three]
    simp [threeRounds, hz, hp2]
  unfold robustUCBIndex
  split_ifs with h
  · exact absurd h hc
  · simp only [firstPlusLevel, hfirst, pullCount_threeRounds]
    norm_num

/-! ## Policies following Robust UCB -/

/-- With one arm, every policy follows Robust UCB: the only arm has the largest index. -/
example (est : MeanEstimator) (ε c v : ℝ) (π : Policy 1) : FollowsRobustUCB est ε c v π := by
  intro t h
  have hset : {i : Fin 1 | ∀ j, robustUCBIndex est ε c v h j ≤ robustUCBIndex est ε c v h i} =
      Set.univ := by
    ext i
    simp [Subsingleton.elim _ i]
  rw [hset, measure_univ]

/-- The policy for two arms that always plays arm `0`. -/
noncomputable def alwaysZero : Policy 2 where
  kernel _ := Kernel.const _ (Measure.dirac 0)
  isMarkovKernel_kernel _ := inferInstance

/-- It does not follow Robust UCB: after one round in which arm `0` is played, arm `1` has not
been played, so its index `+∞` exceeds the finite index of arm `0`. -/
example (est : MeanEstimator) (ε c v : ℝ) : ¬ FollowsRobustUCB est ε c v alwaysZero := by
  intro hf
  have h0 : pullCount 0 (oneRound (k := 2) 0) ≠ 0 := by simp [pullCount, oneRound]
  have h1 : pullCount 1 (oneRound (k := 2) 0) = 0 := by simp [pullCount, oneRound]
  have hnot : (0 : Fin 2) ∉ {i : Fin 2 | ∀ j, robustUCBIndex est ε c v (oneRound (k := 2) 0) j ≤
      robustUCBIndex est ε c v (oneRound (k := 2) 0) i} := by
    intro hmem
    have hle := hmem 1
    unfold robustUCBIndex at hle
    split_ifs at hle
    exact EReal.coe_ne_top _ (top_le_iff.mp hle)
  have := hf 1 (oneRound (k := 2) 0)
  simp only [alwaysZero, Kernel.const_apply] at this
  rw [Measure.dirac_apply, Set.indicator_of_notMem hnot] at this
  exact zero_ne_one this

end CSLibExtTest.MachineLearning.RobustUCB
