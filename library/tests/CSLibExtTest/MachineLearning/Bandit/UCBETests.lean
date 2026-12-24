/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.UCBE

/-!
# UCB-E tests

* An arm never pulled is pulled before every pulled arm, whatever the rewards.
* After one pull of each of two arms with equal rewards, both arms meet the sampling rule of
  UCB-E, and the least-index policy pulls arm `0`.
* With equal mean rewards, the exploration bonus decides for `a > 0`; for `a ≤ 0` both bonuses
  are `0` and the arms tie.
* The recommendation compares mean rewards, an arm never pulled counting as `0`.
* The cyclic policy does not follow UCB-E.
* Under the canonical law of two rounds on two arms, the least-index policy pulls each arm once.
-/

namespace CSLibExtTest.MachineLearning.Bandit.UCBE

open MeasureTheory ProbabilityTheory Finset
open Cslib.MachineLearning Cslib.MachineLearning.Bandit

/-! ## The sampling rule -/

/-- An arm never pulled comes first: after one round on arm `0`, with any reward and any
parameter, UCB-E pulls arm `1`. -/
example (a r : ℝ) : UCB.ucbArm (Real.exp (-(a / 2))) (![(0, r)] : History 2 1) = 1 := by
  have h0 : pullCount (0 : Fin 2) (![(0, r)] : History 2 1) = 1 := by simp [pullCount]
  have h1 : pullCount (1 : Fin 2) (![(0, r)] : History 2 1) = 0 := by simp [pullCount]
  have hz := pullCount_eq_zero_of_isMaxOn_ucbIndex h1
    (isMaxOn_univ_iff.2 (UCB.ucbIndex_le_ucbArm (Real.exp (-(a / 2))) (![(0, r)] : History 2 1)))
  revert hz
  generalize UCB.ucbArm (Real.exp (-(a / 2))) (![(0, r)] : History 2 1) = j
  fin_cases j <;> simp [h0]

/-- One pull of each of two arms, with rewards `x` and `y`. -/
abbrev eachOnce (x y : ℝ) : History 2 2 := ![(0, x), (1, y)]

theorem ucbIndex_eachOnce (a x y : ℝ) (i : Fin 2) :
    UCB.ucbIndex (Real.exp (-(a / 2))) (eachOnce x y) i =
      ((![x, y] i + √a : ℝ) : EReal) := by
  have hc (j : Fin 2) : pullCount j (eachOnce x y) = 1 := by
    rw [pullCount_eq_sum, Fin.sum_univ_two]
    fin_cases j <;> simp
  rw [ucbIndex_exp_neg_half, hc]
  fin_cases i <;> simp [UCB.rewardSum, Fin.sum_univ_two]

/-- With equal rewards, both arms meet the sampling rule, and the least-index policy pulls arm
`0`. -/
example (a x : ℝ) :
    IsMaxOn (UCB.ucbIndex (Real.exp (-(a / 2))) (eachOnce x x)) Set.univ 1 ∧
      UCB.ucbArm (Real.exp (-(a / 2))) (eachOnce x x) = 0 := by
  have hmax (i : Fin 2) : IsMaxOn (UCB.ucbIndex (Real.exp (-(a / 2))) (eachOnce x x)) Set.univ i :=
    isMaxOn_univ_iff.2 fun j ↦ by
      rw [ucbIndex_eachOnce, ucbIndex_eachOnce]
      fin_cases i <;> fin_cases j <;> simp
  exact ⟨hmax 1, le_antisymm (ucbArm_le_of_isMaxOn (hmax 0)) (Fin.zero_le _)⟩

/-- Two pulls of arm `0` and one of arm `1`, all with reward `x`. -/
abbrev twiceOnce (x : ℝ) : History 2 3 := ![(0, x), (0, x), (1, x)]

theorem ucbIndex_twiceOnce (a x : ℝ) :
    UCB.ucbIndex (Real.exp (-(a / 2))) (twiceOnce x) 0 = ((x + √(a / 2) : ℝ) : EReal) ∧
      UCB.ucbIndex (Real.exp (-(a / 2))) (twiceOnce x) 1 = ((x + √a : ℝ) : EReal) := by
  have hc0 : pullCount 0 (twiceOnce x) = 2 := by
    rw [pullCount_eq_sum, Fin.sum_univ_three]
    simp
  have hc1 : pullCount 1 (twiceOnce x) = 1 := by
    rw [pullCount_eq_sum, Fin.sum_univ_three]
    simp
  rw [ucbIndex_exp_neg_half, ucbIndex_exp_neg_half, hc0, hc1]
  refine ⟨?_, ?_⟩
  · simp only [OfNat.ofNat_ne_zero, ite_false, UCB.rewardSum, Fin.sum_univ_three]
    norm_num
  · simp [UCB.rewardSum, Fin.sum_univ_three]

/-- For `a > 0`, the arm pulled less often has the larger bonus and is pulled. -/
example (x : ℝ) {a : ℝ} (ha : 0 < a) :
    UCB.ucbArm (Real.exp (-(a / 2))) (twiceOnce x) = 1 := by
  obtain ⟨h0, h1⟩ := ucbIndex_twiceOnce a x
  have hlt : √(a / 2) < √a := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have key : ∀ j : Fin 2, UCB.ucbIndex (Real.exp (-(a / 2))) (twiceOnce x) 1 ≤
      UCB.ucbIndex (Real.exp (-(a / 2))) (twiceOnce x) j → j = 1 := by
    refine Fin.forall_fin_two.2 ⟨fun hj ↦ ?_, fun _ ↦ rfl⟩
    rw [h0, h1, EReal.coe_le_coe_iff] at hj
    linarith
  exact key _ (UCB.ucbIndex_le_ucbArm _ _ 1)

/-- For `a ≤ 0`, both bonuses are `0`, the arms tie and the least-index policy pulls arm `0`. -/
example (x : ℝ) {a : ℝ} (ha : a ≤ 0) :
    UCB.ucbArm (Real.exp (-(a / 2))) (twiceOnce x) = 0 := by
  obtain ⟨h0, h1⟩ := ucbIndex_twiceOnce a x
  have hs : √(a / 2) = √a := by
    rw [Real.sqrt_eq_zero'.2 ha, Real.sqrt_eq_zero'.2 (by linarith)]
  refine le_antisymm (ucbArm_le_of_isMaxOn (isMaxOn_univ_iff.2 ?_)) (Fin.zero_le _)
  refine Fin.forall_fin_two.2 ⟨le_rfl, ?_⟩
  rw [h0, h1, hs]

/-- The cyclic policy does not follow UCB-E: after one pull of each arm with rewards `0` and `1`,
it pulls arm `0`, whose index is smaller. -/
example (a : ℝ) (J : (n : ℕ) → History 2 n → Fin 2) : ¬ IsUCBE a uniformPolicy J := by
  intro hπ
  have h := hπ.ae_isMaxOn_kernel 2 (eachOnce 0 1)
  have hk : uniformPolicy.kernel 2 (eachOnce 0 1) = Measure.dirac 0 := by
    rw [uniformPolicy, Kernel.deterministic_apply]
    rfl
  rw [hk, ae_dirac_eq] at h
  have h10 := isMaxOn_univ_iff.1 (Filter.eventually_pure.1 h) 1
  rw [ucbIndex_eachOnce, ucbIndex_eachOnce, EReal.coe_le_coe_iff] at h10
  norm_num at h10

/-! ## The recommendation rule -/

/-- Arm `0` has mean reward `1/2` and arm `1` mean reward `2/5`: arm `0` is recommended. -/
example : historyRecommendation 3 (![(0, 0), (0, 1), (1, 2 / 5)] : History 2 3) = 0 := by
  have hc0 : pullCount 0 (![(0, 0), (0, 1), (1, 2 / 5)] : History 2 3) = 2 := by
    rw [pullCount_eq_sum, Fin.sum_univ_three]
    simp
  have hc1 : pullCount 1 (![(0, 0), (0, 1), (1, 2 / 5)] : History 2 3) = 1 := by
    rw [pullCount_eq_sum, Fin.sum_univ_three]
    simp
  refine le_antisymm (historyRecommendation_le_of_isMaxOn (isMaxOn_univ_iff.2 ?_))
    (Fin.zero_le _)
  refine Fin.forall_fin_two.2 ⟨le_rfl, ?_⟩
  simp only [hc0, hc1, UCB.rewardSum, Fin.sum_univ_three]
  norm_num

/-- An arm never pulled counts as `0`: after one negative reward of arm `0`, arm `1` is
recommended. -/
example : historyRecommendation 1 (![(0, -1)] : History 2 1) = 1 := by
  have hc0 : pullCount 0 (![(0, -1)] : History 2 1) = 1 := by
    rw [pullCount_eq_sum]
    simp
  have hc1 : pullCount 1 (![(0, -1)] : History 2 1) = 0 := by
    rw [pullCount_eq_sum]
    simp
  have key : ∀ j : Fin 2,
      UCB.rewardSum 1 (![(0, -1)] : History 2 1) / pullCount 1 (![(0, -1)] : History 2 1) ≤
        UCB.rewardSum j (![(0, -1)] : History 2 1) / pullCount j (![(0, -1)] : History 2 1) →
          j = 1 := by
    refine Fin.forall_fin_two.2 ⟨fun hj ↦ ?_, fun _ ↦ rfl⟩
    simp only [hc0, hc1, UCB.rewardSum] at hj
    norm_num at hj
  exact key _ (isMaxOn_univ_iff.1
    ((isUCBE_ucb (k := 2) 0).isMaxOn_recommendation 1 (![(0, -1)] : History 2 1)) 1)

/-! ## The canonical bandit model -/

/-- On any two-armed bandit, two rounds of the least-index policy pull each arm once, almost
surely. -/
example (ν : StochasticBandit 2) (a : ℝ) :
    ∀ᵐ h ∂canonicalLaw ν (UCB.ucb (Real.exp (-(a / 2)))) 2, ∀ i, pullCount i h = 1 := by
  filter_upwards [(isUCBE_ucb a).ae_pullCount_take_eq_one ν le_rfl] with h hh i
  simpa [Fin.take_eq_self] using hh i

/-- On any two-armed bandit, every arm is pulled in five rounds of the least-index policy, almost
surely. -/
example (ν : StochasticBandit 2) (a : ℝ) :
    ∀ᵐ h ∂canonicalLaw ν (UCB.ucb (Real.exp (-(a / 2)))) 5, ∀ i, 0 < pullCount i h :=
  (isUCBE_ucb a).ae_pullCount_pos ν (by norm_num)

end CSLibExtTest.MachineLearning.Bandit.UCBE
