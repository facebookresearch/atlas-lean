/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.AverageModel

/-!
# Tests for the value in the average model

* One model: the average of the values is the value in the average model.
* Independent rows without a way back: three states, the first going to the second or to the end
  with weights `1/2`; every hypothesis of the theorem is proved.
* Two equally likely models with the probability `0` or `1` and `γ = 9/10`: staying alive with
  `r = 1` has the average value `11/2` against `20/11` in the average model; trying a goal of
  value `G > 0` has `9/20 ⋅ G` against `9/11 ⋅ G`; both strict inequalities with every hypothesis
  proved.
* Two steps with the same probability: `γ² / 2` against `γ² / 4`.
* Waiting or cashing in: `11/2 > 3` on average but `20/11 < 3` in the average model.
-/

open Matrix

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
  Cslib.Algorithms.Lean.MarkovDecision.AverageModel

namespace CSLibExtTest.Algorithms.Lean.MDP.AverageModel

/-! ### One model -/

-- With one model the average of the values is the value in the average model.
example {S : Type} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S)
    (c : S → ℝ) (s : S) :
    meanValue (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ P) (fun _ ↦ hP) (γ := 1 / 2) (by norm_num)
        (by norm_num) c s =
      mrpValue (meanModel (fun _ : Unit ↦ (1 : ℝ)) fun _ ↦ P)
        (meanModel_mem_rowStochastic (fun _ ↦ zero_le_one) (by simp) fun _ ↦ hP)
        (γ := 1 / 2) (by norm_num) (by norm_num) c s := by
  have h : meanModel (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ P) = P := by simp [meanModel]
  simp only [meanValue, Finset.univ_unique, Finset.sum_singleton, one_mul]
  congr 1
  exact h.symm

/-! ### Independent rows without a way back -/

-- The candidate rows: state `0` goes to `1` or to the end `2`, each with weight `1/2`; state `1`
-- goes to the end.
@[nolint docBlame]
private def rows : Fin 3 → Bool → Fin 3 → ℝ := fun s b ↦
  if s = 0 then (if b then ![0, 1, 0] else ![0, 0, 1]) else ![0, 0, 1]

private theorem rows_stoch : ∀ s i, (∀ s', 0 ≤ rows s i s') ∧ ∑ s', rows s i s' = 1 := by
  intro s i
  fin_cases s <;> cases i <;> refine ⟨fun s' ↦ ?_, ?_⟩ <;>
    first | (fin_cases s' <;> simp [rows]) | simp [rows, Fin.sum_univ_three]

-- With the reward `1` in state `1`, the average of the values is the value in the average model.
example : meanValue (productWeight fun _ (_ : Bool) ↦ (1 / 2 : ℝ)) (rowModel rows)
      (rowModel_mem_rowStochastic rows_stoch) (γ := 9 / 10) (by norm_num) (by norm_num)
      ![0, 1, 0] 0 =
    mrpValue (meanModel (productWeight fun _ (_ : Bool) ↦ (1 / 2 : ℝ)) (rowModel rows))
      (meanModel_mem_rowStochastic
        (productWeight_nonneg_sum (fun _ _ ↦ by norm_num) fun _ ↦ by norm_num).1
        (productWeight_nonneg_sum (fun _ _ ↦ by norm_num) fun _ ↦ by norm_num).2
        (rowModel_mem_rowStochastic rows_stoch)) (γ := 9 / 10) (by norm_num) (by norm_num)
      ![0, 1, 0] 0 := by
  refine meanValue_rowModel_eq (fun _ _ ↦ by norm_num) (fun _ ↦ by norm_num) rows_stoch
    (by norm_num) (by norm_num) ![2, 1, 0] (fun s ↦ ?_) 0
  fin_cases s
  · left
    intro i s' hne
    cases i <;> fin_cases s' <;> simp_all [rows]
  · left
    intro i s' hne
    fin_cases s' <;> simp_all [rows]
  · right
    refine ⟨rfl, fun i ↦ ?_⟩
    funext s'
    fin_cases s' <;> simp [rows]

/-! ### Two models with weights `1/2` -/

-- The two models: `true` keeps or reaches with probability `1`, `false` with probability `0`.
@[nolint docBlame]
private def p01 : Bool → ℝ := fun b ↦ if b then 1 else 0

private theorem half_sum : ∑ _b : Bool, (1 / 2 : ℝ) = 1 := by norm_num

private theorem p01_mean : ∑ b : Bool, (1 / 2 : ℝ) * p01 b = 1 / 2 := by simp [p01]

-- The weights and the models are admissible.
private theorem alive_stoch (b : Bool) : aliveModel (p01 b) ∈ rowStochastic ℝ (Fin 2) :=
  aliveModel_mem_rowStochastic (by cases b <;> simp [p01]) (by cases b <;> simp [p01])

private theorem alive_mean_stoch :
    meanModel (fun _ : Bool ↦ (1 / 2 : ℝ)) (fun b ↦ aliveModel (p01 b)) ∈
      rowStochastic ℝ (Fin 2) :=
  meanModel_mem_rowStochastic (fun _ ↦ by norm_num) half_sum alive_stoch

-- Staying alive with `γ = 9/10` and `r = 1`: the average value `11/2` against `20/11` in the
-- average model, and the strict inequality.
example : meanValue (fun _ : Bool ↦ (1 / 2 : ℝ)) (fun b ↦ aliveModel (p01 b)) alive_stoch
      (γ := 9 / 10) (by norm_num) (by norm_num) ![1, 0] 0 = 11 / 2 ∧
    mrpValue (meanModel (fun _ : Bool ↦ (1 / 2 : ℝ)) fun b ↦ aliveModel (p01 b)) alive_mean_stoch
      (γ := 9 / 10) (by norm_num) (by norm_num) ![1, 0] 0 = 20 / 11 ∧
    mrpValue (meanModel (fun _ : Bool ↦ (1 / 2 : ℝ)) fun b ↦ aliveModel (p01 b)) alive_mean_stoch
      (γ := 9 / 10) (by norm_num) (by norm_num) ![1, 0] 0 <
    meanValue (fun _ : Bool ↦ (1 / 2 : ℝ)) (fun b ↦ aliveModel (p01 b)) alive_stoch
      (γ := 9 / 10) (by norm_num) (by norm_num) ![1, 0] 0 := by
  refine ⟨?_, ?_, mrpValue_meanModel_aliveModel_lt (fun _ ↦ by norm_num) half_sum alive_stoch
    alive_mean_stoch (by norm_num) (by norm_num) one_pos ⟨true, by norm_num, by
      rw [p01_mean]; simp [p01]⟩⟩
  · simp only [meanValue, mrpValue_aliveModel]
    simp [p01]
    norm_num
  · rw [mrpValue_meanModel_aliveModel half_sum, p01_mean]
    norm_num

private theorem goal_stoch (b : Bool) : goalModel (p01 b) ∈ rowStochastic ℝ (Fin 3) :=
  goalModel_mem_rowStochastic (by cases b <;> simp [p01]) (by cases b <;> simp [p01])

private theorem goal_mean_stoch :
    meanModel (fun _ : Bool ↦ (1 / 2 : ℝ)) (fun b ↦ goalModel (p01 b)) ∈
      rowStochastic ℝ (Fin 3) :=
  meanModel_mem_rowStochastic (fun _ ↦ by norm_num) half_sum goal_stoch

-- Reaching a goal of value `G > 0` with `γ = 9/10`: the average value `9/20 ⋅ G` against
-- `9/11 ⋅ G` in the average model, and the strict inequality.
example {G : ℝ} (hG : 0 < G) :
    meanValue (fun _ : Bool ↦ (1 / 2 : ℝ)) (fun b ↦ goalModel (p01 b)) goal_stoch
      (γ := 9 / 10) (by norm_num) (by norm_num) ![0, G, 0] 0 = 9 / 20 * G ∧
    mrpValue (meanModel (fun _ : Bool ↦ (1 / 2 : ℝ)) fun b ↦ goalModel (p01 b)) goal_mean_stoch
      (γ := 9 / 10) (by norm_num) (by norm_num) ![0, G, 0] 0 = 9 / 11 * G ∧
    meanValue (fun _ : Bool ↦ (1 / 2 : ℝ)) (fun b ↦ goalModel (p01 b)) goal_stoch
      (γ := 9 / 10) (by norm_num) (by norm_num) ![0, G, 0] 0 <
    mrpValue (meanModel (fun _ : Bool ↦ (1 / 2 : ℝ)) fun b ↦ goalModel (p01 b)) goal_mean_stoch
      (γ := 9 / 10) (by norm_num) (by norm_num) ![0, G, 0] 0 := by
  refine ⟨?_, ?_, meanValue_goalModel_lt (fun _ ↦ by norm_num) half_sum
    (fun b ↦ by cases b <;> simp [p01]) goal_stoch goal_mean_stoch (by norm_num) (by norm_num)
    hG ⟨true, by norm_num, by rw [p01_mean]; simp [p01]⟩⟩
  · simp only [meanValue, mrpValue_goalModel]
    simp [p01]
    ring
  · rw [mrpValue_meanModel_goalModel half_sum, p01_mean]
    ring

private theorem two_stoch (b : Bool) : twoStepModel (p01 b) ∈ rowStochastic ℝ (Fin 4) :=
  twoStepModel_mem_rowStochastic (by cases b <;> simp [p01]) (by cases b <;> simp [p01])

private theorem two_mean_stoch :
    meanModel (fun _ : Bool ↦ (1 / 2 : ℝ)) (fun b ↦ twoStepModel (p01 b)) ∈
      rowStochastic ℝ (Fin 4) :=
  meanModel_mem_rowStochastic (fun _ ↦ by norm_num) half_sum two_stoch

-- Two steps with the same unknown probability: `γ² / 2` against `γ² / 4`.
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    meanValue (fun _ : Bool ↦ (1 / 2 : ℝ)) (fun b ↦ twoStepModel (p01 b)) two_stoch hγ0 hγ1
        ![0, 0, 1, 0] 0 = γ ^ 2 / 2 ∧
      mrpValue (meanModel (fun _ : Bool ↦ (1 / 2 : ℝ)) fun b ↦ twoStepModel (p01 b))
        two_mean_stoch hγ0 hγ1 ![0, 0, 1, 0] 0 = γ ^ 2 / 4 := by
  obtain ⟨h1, h2⟩ := meanValue_twoStepModel half_sum two_stoch two_mean_stoch hγ0 hγ1
  refine ⟨?_, ?_⟩
  · rw [h1]
    simp [p01]
    ring
  · rw [h2, p01_mean]
    ring

/-! ### Two policies -/

-- Waiting has the larger average value, `11/2 > 3`, but the smaller value in the average model,
-- `20/11 < 3`.
example : (1 / 2 : ℝ) * policyValue (waitOrCash 0) (9 / 10)
      (stochastic_waitOrCash le_rfl zero_le_one) (by norm_num) (by norm_num) (fun _ ↦ true) 0 +
      (1 / 2) * policyValue (waitOrCash 1) (9 / 10) (stochastic_waitOrCash zero_le_one le_rfl)
        (by norm_num) (by norm_num) (fun _ ↦ true) 0 >
    (1 / 2 : ℝ) * policyValue (waitOrCash 0) (9 / 10)
      (stochastic_waitOrCash le_rfl zero_le_one) (by norm_num) (by norm_num) (fun _ ↦ false) 0 +
      (1 / 2) * policyValue (waitOrCash 1) (9 / 10) (stochastic_waitOrCash zero_le_one le_rfl)
        (by norm_num) (by norm_num) (fun _ ↦ false) 0 ∧
    policyValue (waitOrCash (1 / 2)) (9 / 10) (stochastic_waitOrCash (by norm_num) (by norm_num))
        (by norm_num) (by norm_num) (fun _ ↦ true) 0 <
      policyValue (waitOrCash (1 / 2)) (9 / 10)
        (stochastic_waitOrCash (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
        (fun _ ↦ false) 0 := by
  obtain ⟨-, h1, h2, h3, h4⟩ := waitOrCash_ranking (stochastic_waitOrCash le_rfl zero_le_one)
    (stochastic_waitOrCash zero_le_one le_rfl) (stochastic_waitOrCash (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  rw [h1, h2, h3, h4]
  norm_num

end CSLibExtTest.Algorithms.Lean.MDP.AverageModel
