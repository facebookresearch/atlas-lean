/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.OptimisticDeterministicLearning
import Mathlib.Tactic

/-!
# Tests for optimistic learning in deterministic episodic processes

A combination lock with two stages: states `0` (on the path) and `1` (lost), actions `0` and `1`.
Action `1` in state `0` keeps the learner on the path, every other move loses it, and only action
`1` in state `0` at the last stage pays `1`.

* With the initial table `H - h` and ties broken towards action `0`, the learner loses `1` in each
  of the episodes `0, 1, 2, 3` and is optimal from episode `4` on. The first theorem bounds the
  total loss by the initial overestimate `10`, the second by `|S| |A| H (H + 1) / 2 = 12`.
* Uniformly random actions collect the reward in exactly one of the four action sequences, with
  probability `2⁻²` per episode, so their expected loss is `3 / 4` in every episode.
-/

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.OptimisticDeterministicLearningTests

-- The largest of two entries.
private theorem sup'_fin2 (q : Fin 2 → ℝ) : univ.sup' univ_nonempty q = max (q 0) (q 1) := by
  refine le_antisymm (sup'_le _ _ fun b _ => ?_) (max_le (le_sup' _ (mem_univ 0))
    (le_sup' _ (mem_univ 1)))
  fin_cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

/-! ### The combination lock -/

private def lockF : Fin 2 → Fin 2 → Fin 2 → Fin 2 := fun _ s a => if s = 0 ∧ a = 1 then 0 else 1

private noncomputable def lockR : Fin 2 → Fin 2 → Fin 2 → ℝ := fun h s a =>
  if h = 1 ∧ s = 0 ∧ a = 1 then 1 else 0

-- The optimal action values.
private noncomputable def lockQs : Fin 3 → Fin 2 → Fin 2 → ℝ :=
  ![![![0, 1], ![0, 0]], ![![0, 1], ![0, 0]], ![![0, 0], ![0, 0]]]

-- The tables at the start of the episodes `0, 1, 2, 3` and from `4` on.
private noncomputable def lockQ : ℕ → Fin 3 → Fin 2 → Fin 2 → ℝ
  | 0 => ![![![2, 2], ![2, 2]], ![![1, 1], ![1, 1]], ![![0, 0], ![0, 0]]]
  | 1 => ![![![1, 2], ![2, 2]], ![![1, 1], ![0, 1]], ![![0, 0], ![0, 0]]]
  | 2 => ![![![1, 1], ![2, 2]], ![![0, 1], ![0, 1]], ![![0, 0], ![0, 0]]]
  | 3 => ![![![1, 1], ![2, 2]], ![![0, 1], ![0, 0]], ![![0, 0], ![0, 0]]]
  | _ => ![![![0, 1], ![2, 2]], ![![0, 1], ![0, 0]], ![![0, 0], ![0, 0]]]

-- The visited states and the actions, greedy with ties broken towards action `0`.
private def lockX : ℕ → Fin 3 → Fin 2
  | 0 => ![0, 1, 1]
  | 1 => ![0, 0, 1]
  | 2 => ![0, 1, 1]
  | 3 => ![0, 1, 1]
  | _ => ![0, 0, 0]

private def lockA : ℕ → Fin 2 → Fin 2
  | 0 => ![0, 0]
  | 1 => ![1, 0]
  | 2 => ![0, 1]
  | 3 => ![0, 0]
  | _ => ![1, 1]

private theorem lockQs_last : ∀ s b, lockQs (Fin.last 2) s b = 0 := by
  intro s b; fin_cases s <;> fin_cases b <;> rfl

private theorem lockQs_rec : ∀ h s b, lockQs h.castSucc s b =
    lockR h s b + univ.sup' univ_nonempty (lockQs h.succ (lockF h s b)) := by
  intro h s b
  simp only [sup'_fin2]
  fin_cases h <;> fin_cases s <;> fin_cases b <;> simp [lockQs, lockR, lockF]

private theorem lockQ0 : ∀ h s b, lockQ 0 h s b = 2 - (h : ℕ) := by
  intro h s b; fin_cases h <;> fin_cases s <;> fin_cases b <;> norm_num [lockQ]

private theorem lockQ_last : ∀ k s b, lockQ k (Fin.last 2) s b = 0 := by
  intro k s b
  rcases k with _ | _ | _ | _ | k <;> fin_cases s <;> fin_cases b <;> rfl

private theorem lockX_succ : ∀ k h, lockX k h.succ = lockF h (lockX k h.castSucc) (lockA k h) := by
  intro k h
  rcases k with _ | _ | _ | _ | k <;> fin_cases h <;> rfl

private theorem lock_greedy : ∀ k h b, lockQ k h.castSucc (lockX k h.castSucc) b ≤
    lockQ k h.castSucc (lockX k h.castSucc) (lockA k h) := by
  intro k h b
  rcases k with _ | _ | _ | _ | k <;> fin_cases h <;> fin_cases b <;>
    norm_num [lockQ, lockX, lockA]

private theorem lock_update : ∀ k h s b, lockQ (k + 1) h.castSucc s b =
    if s = lockX k h.castSucc ∧ b = lockA k h then
      lockR h s b + univ.sup' univ_nonempty (lockQ k h.succ (lockX k h.succ))
    else lockQ k h.castSucc s b := by
  intro k h s b
  simp only [sup'_fin2]
  rcases k with _ | _ | _ | _ | k <;> fin_cases h <;> fin_cases s <;> fin_cases b <;>
    norm_num [lockQ, lockX, lockA, lockR]

-- The loss of each episode: `1` in the episodes `0, 1, 2, 3`, then `0`.
private theorem lock_loss (k : ℕ) :
    univ.sup' univ_nonempty (lockQs 0 (lockX k 0)) -
      ∑ h, lockR h (lockX k h.castSucc) (lockA k h) = if k < 4 then 1 else 0 := by
  simp only [sup'_fin2, Fin.sum_univ_two]
  rcases k with _ | _ | _ | _ | k <;> norm_num [lockQs, lockX, lockA, lockR]

-- The first theorem bounds the total loss by the initial overestimate `10`; the learner is optimal
-- from episode `4` on, after a total loss of exactly `4`.
example : (∀ K, ∑ k ∈ range K, (univ.sup' univ_nonempty (lockQs 0 (lockX k 0)) -
      ∑ h, lockR h (lockX k h.castSucc) (lockA k h)) ≤ 10) ∧
    (∀ k, 4 ≤ k → univ.sup' univ_nonempty (lockQs 0 (lockX k 0)) =
      ∑ h, lockR h (lockX k h.castSucc) (lockA k h)) ∧
    ∀ K, 4 ≤ K → ∑ k ∈ range K, (univ.sup' univ_nonempty (lockQs 0 (lockX k 0)) -
      ∑ h, lockR h (lockX k h.castSucc) (lockA k h)) = 4 := by
  obtain ⟨-, -, -, htot, -⟩ := optimistic_deterministic_learning_regret lockF lockR lockQs
    lockQs_last lockQs_rec lockQ lockX lockA (fun h s b => by
      rw [lockQ0]
      fin_cases h <;> fin_cases s <;> fin_cases b <;> norm_num [lockQs])
    lockQ_last lockX_succ lock_greedy lock_update
  have hΦ : ∑ h : Fin 2, ∑ s, ∑ b, (lockQ 0 h.castSucc s b - lockQs h.castSucc s b) = 10 := by
    simp only [Fin.sum_univ_two]
    norm_num [lockQ, lockQs]
  refine ⟨fun K => (htot K).trans hΦ.le, fun k hk => ?_, fun K hK => ?_⟩
  · have := lock_loss k
    simp only [show ¬k < 4 by omega, ite_false] at this
    linarith
  · simp only [lock_loss]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hK
    rw [sum_range_add]
    simp only [sum_range_succ, sum_range_zero]
    norm_num

/-! ### The same lock as a tabular episodic process -/

private noncomputable def lockMDP : CountableEpisodicMDP (Fin 2) (Fin 2) 2 where
  reward := lockR
  reward_mem_Icc h s a := by
    simp only [lockR]
    split_ifs <;> norm_num
  trans h s a := PMF.pure (lockF h s a)

-- The second theorem bounds both the total loss and the number of suboptimal episodes by
-- `|S| |A| H (H + 1) / 2 = 12`.
example : ∀ K, ∑ k ∈ range K, (lockMDP.optimalValue 0 (lockX k 0) -
      ∑ h, lockMDP.reward h (lockX k h.castSucc) (lockA k h)) ≤ 12 ∧
    (((range K).filter fun k => lockMDP.optimalValue 0 (lockX k 0) ≠
      ∑ h, lockMDP.reward h (lockX k h.castSucc) (lockA k h)).card : ℝ) ≤ 12 := by
  obtain ⟨-, htot, hcnt⟩ := optimistic_deterministic_learning_episodicMDP lockMDP lockF
    (fun _ _ _ => rfl) lockQ lockX lockA lockQ0 lockQ_last lockX_succ lock_greedy lock_update
  have h12 : (Fintype.card (Fin 2) * Fintype.card (Fin 2) * (2 : ℕ) * ((2 : ℕ) + 1) / 2 : ℝ) =
      12 := by norm_num
  intro K
  refine ⟨(htot K).trans h12.le, (hcnt (fun h s b => ?_) K).trans h12.le⟩
  simp only [lockMDP, lockR]
  split_ifs <;> simp

/-! ### Random actions -/

-- The reward collected from state `0` by the action sequence `(a₀, a₁)`.
private noncomputable def lockReturn (a₀ a₁ : Fin 2) : ℝ :=
  lockR 0 0 a₀ + lockR 1 (lockF 0 0 a₀) a₁

-- Only the sequence `(1, 1)` collects the reward: uniformly random actions collect it with
-- probability `2⁻²`, and lose `3 / 4` in expectation in every episode.
example : (∀ a₀ a₁, lockReturn a₀ a₁ = if a₀ = 1 ∧ a₁ = 1 then 1 else 0) ∧
    ∑ a₀, ∑ a₁, (1 / 4 : ℝ) * lockReturn a₀ a₁ = 1 / 4 ∧
    ∑ a₀, ∑ a₁, (1 / 4 : ℝ) * (1 - lockReturn a₀ a₁) = 3 / 4 := by
  have hret : ∀ a₀ a₁, lockReturn a₀ a₁ = if a₀ = 1 ∧ a₁ = 1 then 1 else 0 := by
    intro a₀ a₁
    fin_cases a₀ <;> fin_cases a₁ <;> simp [lockReturn, lockR, lockF]
  refine ⟨hret, ?_, ?_⟩ <;> simp only [Fin.sum_univ_two, hret] <;> norm_num

end Cslib.Algorithms.Lean.MarkovDecision.OptimisticDeterministicLearningTests
