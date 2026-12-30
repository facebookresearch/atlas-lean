/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.BlackwellOptimality
import Mathlib.Tactic

/-!
# Tests for Blackwell optimality

* Take or wait: at the first state, taking earns `1` and stops, while waiting earns `3` one step
  later and then stops. Taking is optimal exactly for `γ ≤ 1/3` and waiting exactly for
  `γ ≥ 1/3`, so both are optimal at `1/3` and the inclusions of the theorem can be strict, every
  set of breakpoints as in the theorem contains `1/3`, and every Blackwell-optimal set contains the
  policy that waits and not the one that takes.
* One action: there is one deterministic policy, it is optimal for every discount factor, and it
  is Blackwell-optimal.
-/

open Cslib.Algorithms.Lean.MarkovDecision Finset

namespace CSLibExtTest.Algorithms.Lean.MDP.BlackwellOptimalityTests

/-! ### Take or wait -/

/-- At state `0`, action `0` earns `1` and moves to the absorbing state `2`, and action `1` earns
`0` and moves to state `1`, which earns `3` and moves to state `2`; state `2` earns nothing. -/
noncomputable def takeOrWait : MDP (Fin 3) (Fin 2) ℝ where
  reward s a := if s = 0 then (if a = 0 then 1 else 0) else if s = 1 then 3 else 0
  prob s a s' := if s = 0 ∧ a = 1 then (if s' = 1 then 1 else 0) else (if s' = 2 then 1 else 0)

theorem takeOrWait_stochastic : takeOrWait.Stochastic :=
  ⟨fun _ _ _ ↦ by simp only [takeOrWait]; split_ifs <;> norm_num,
    fun s a ↦ by fin_cases s <;> fin_cases a <;> simp [takeOrWait]⟩

theorem policyValue_takeOrWait {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : Fin 3 → Fin 2) :
    policyValue takeOrWait γ takeOrWait_stochastic hγ0 hγ1 σ =
      fun s ↦ if s = 0 then (if σ 0 = 0 then 1 else 3 * γ) else if s = 1 then 3 else 0 := by
  refine (eq_policyValue_of_policyBellman_eq takeOrWait_stochastic hγ0 hγ1 σ ?_).symm
  funext s
  generalize ha : σ 0 = a
  fin_cases s <;> fin_cases a <;>
    simp [policyBellman, qValue, takeOrWait, Fin.sum_univ_three, ha, mul_comm γ 3]

theorem sup'_fin_two (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) := by
  refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_)
    (max_le (le_sup' f (mem_univ 0)) (le_sup' f (mem_univ 1)))
  fin_cases a
  exacts [le_max_left _ _, le_max_right _ _]

theorem optimalValue_takeOrWait {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optimalValue takeOrWait γ takeOrWait_stochastic hγ0 hγ1 =
      fun s ↦ if s = 0 then max 1 (3 * γ) else if s = 1 then 3 else 0 := by
  refine (eq_optimalValue_of_bellman_eq takeOrWait_stochastic hγ0 hγ1 ?_).symm
  funext s
  fin_cases s <;> simp [bellman, sup'_fin_two, qValue, takeOrWait, Fin.sum_univ_three, mul_comm]

-- At the breakpoint `1/3` both policies are optimal, and taking is no longer optimal at `1/2`:
-- the inclusions of the theorem can be strict.
example : policyValue takeOrWait (1 / 3) takeOrWait_stochastic (by norm_num) (by norm_num)
      (fun _ ↦ 0) =
        optimalValue takeOrWait (1 / 3) takeOrWait_stochastic (by norm_num) (by norm_num) ∧
    policyValue takeOrWait (1 / 3) takeOrWait_stochastic (by norm_num) (by norm_num)
      (fun _ ↦ 1) =
        optimalValue takeOrWait (1 / 3) takeOrWait_stochastic (by norm_num) (by norm_num) ∧
    policyValue takeOrWait (1 / 2) takeOrWait_stochastic (by norm_num) (by norm_num)
      (fun _ ↦ 0) ≠
        optimalValue takeOrWait (1 / 2) takeOrWait_stochastic (by norm_num) (by norm_num) := by
  simp only [policyValue_takeOrWait, optimalValue_takeOrWait]
  refine ⟨funext fun s ↦ by norm_num, funext fun s ↦ by norm_num, fun h ↦ ?_⟩
  have := congrFun h 0
  norm_num at this

-- Taking is optimal at `γ = 1/3` and not beyond, so every set of breakpoints contains `1/3`.
theorem mem_of_forall_notMem (F : Finset ℝ)
    (hF : ∀ (γ γ' : ℝ) (h0 : 0 ≤ γ) (hle : γ ≤ γ') (h1 : γ' < 1),
      (∀ x ∈ F, x ∉ Set.Ico γ γ') → ∀ σ : Fin 3 → Fin 2,
        policyValue takeOrWait γ takeOrWait_stochastic h0 (hle.trans_lt h1) σ =
            optimalValue takeOrWait γ takeOrWait_stochastic h0 (hle.trans_lt h1) →
          policyValue takeOrWait γ' takeOrWait_stochastic (h0.trans hle) h1 σ =
            optimalValue takeOrWait γ' takeOrWait_stochastic (h0.trans hle) h1) :
    (1 / 3 : ℝ) ∈ F := by
  by_contra hn
  set G := insert 1 (F.filter fun x ↦ 1 / 3 < x)
  have hG : G.Nonempty := insert_nonempty _ _
  have hGgt : ∀ x ∈ G, 1 / 3 < x := fun x hx ↦ by
    rcases mem_insert.1 hx with h | h
    · rw [h]
      norm_num
    · exact (mem_filter.1 h).2
  have hm := hGgt _ (min'_mem G hG)
  have hm1 : G.min' hG ≤ 1 := min'_le _ _ (mem_insert_self _ _)
  have hle : (1 / 3 : ℝ) ≤ (1 / 3 + G.min' hG) / 2 := by linarith
  have hlt1 : (1 / 3 + G.min' hG) / 2 < 1 := by linarith
  have hnot : ∀ x ∈ F, x ∉ Set.Ico (1 / 3) ((1 / 3 + G.min' hG) / 2) := fun x hx hx' ↦ by
    have hx13 : 1 / 3 < x := lt_of_le_of_ne hx'.1 fun h ↦ hn (h ▸ hx)
    have := min'_le G x (mem_insert_of_mem (mem_filter.2 ⟨hx, hx13⟩))
    linarith [hx'.2]
  have h := hF (1 / 3) _ (by norm_num) hle hlt1 hnot (fun _ ↦ 0)
  rw [policyValue_takeOrWait, optimalValue_takeOrWait, policyValue_takeOrWait,
    optimalValue_takeOrWait] at h
  have h2 := congrFun (h (by simp)) 0
  simp only [↓reduceIte] at h2
  have : (1 : ℝ) < 3 * ((1 / 3 + G.min' hG) / 2) := by linarith
  rw [max_eq_right this.le] at h2
  linarith

-- Every Blackwell-optimal set contains the policy that waits and not the one that takes.
theorem wait_mem_and_take_notMem (γ₀ : ℝ) (hγ₀ : 0 ≤ γ₀) (hγ₀1 : γ₀ < 1)
    (B : Finset (Fin 3 → Fin 2))
    (hB : ∀ (γ : ℝ) (hγ : γ₀ < γ) (h1 : γ < 1) (σ : Fin 3 → Fin 2), σ ∈ B ↔
      policyValue takeOrWait γ takeOrWait_stochastic (hγ₀.trans hγ.le) h1 σ =
        optimalValue takeOrWait γ takeOrWait_stochastic (hγ₀.trans hγ.le) h1) :
    (fun _ ↦ 1) ∈ B ∧ (fun _ ↦ 0) ∉ B := by
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = (max γ₀ (1 / 3) + 1) / 2 := ⟨_, rfl⟩
  have hγ : γ₀ < γ := by
    have := le_max_left γ₀ (1 / 3)
    have : max γ₀ (1 / 3) < 1 := max_lt hγ₀1 (by norm_num)
    linarith [hγdef]
  have hγ3 : 1 / 3 < γ := by
    have := le_max_right γ₀ (1 / 3)
    have : max γ₀ (1 / 3) < 1 := max_lt hγ₀1 (by norm_num)
    linarith [hγdef]
  have hγ1 : γ < 1 := by
    have : max γ₀ (1 / 3) < 1 := max_lt hγ₀1 (by norm_num)
    linarith [hγdef]
  have hmax : max 1 (3 * γ) = 3 * γ := max_eq_right (by linarith)
  constructor
  · rw [hB γ hγ hγ1, policyValue_takeOrWait, optimalValue_takeOrWait]
    funext s
    simp [hmax]
  · rw [hB γ hγ hγ1, policyValue_takeOrWait, optimalValue_takeOrWait]
    intro h
    have := congrFun h 0
    simp only [↓reduceIte, hmax] at this
    linarith

-- The theorem applies: its breakpoints contain `1/3`, and waiting is Blackwell-optimal.
example : ∃ F : Finset ℝ, (1 / 3 : ℝ) ∈ F ∧ ∃ γ₀ : ℝ, γ₀ < 1 ∧ ∃ B : Finset (Fin 3 → Fin 2),
    (fun _ ↦ 1) ∈ B ∧ (fun _ ↦ 0) ∉ B := by
  obtain ⟨F, -, -, h1, -, γ₀, hγ₀, hγ₀1, B, -, -, hB⟩ :=
    exists_blackwell_optimal_policies takeOrWait_stochastic
  exact ⟨F, mem_of_forall_notMem F h1, γ₀, hγ₀1, B, wait_mem_and_take_notMem γ₀ hγ₀ hγ₀1 B hB⟩

/-! ### One action -/

/-- Two states and one action: both states move to state `1`, which earns `1`. -/
noncomputable def oneAction : MDP (Fin 2) Unit ℝ where
  reward s _ := if s = 1 then 1 else 0
  prob _ _ s' := if s' = 1 then 1 else 0

theorem oneAction_stochastic : oneAction.Stochastic :=
  ⟨fun _ _ _ ↦ by simp only [oneAction]; split_ifs <;> norm_num, fun _ _ ↦ by simp [oneAction]⟩

-- With one action, the only deterministic policy is optimal for every discount factor, and it is
-- Blackwell-optimal.
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : Fin 2 → Unit) :
    policyValue oneAction γ oneAction_stochastic hγ0 hγ1 σ =
      optimalValue oneAction γ oneAction_stochastic hγ0 hγ1 := by
  rw [← policyValue_greedy oneAction_stochastic hγ0 hγ1]
  congr 1

example : ∃ γ₀ : ℝ, γ₀ < 1 ∧ ∃ B : Finset (Fin 2 → Unit), ∀ σ, σ ∈ B := by
  obtain ⟨-, -, -, -, -, γ₀, -, hγ₀1, B, ⟨σ₀, hσ₀⟩, -, -⟩ :=
    exists_blackwell_optimal_policies oneAction_stochastic
  exact ⟨γ₀, hγ₀1, B, fun σ ↦ Subsingleton.elim σ₀ σ ▸ hσ₀⟩

/-! ### One policy for every discount factor close to one -/

-- Neither a distinguished state nor a decidable equality on states is needed here.
example {S A : Type*} [instS : Fintype S] [instA : Fintype A] [hA : Nonempty A]
    {M : MDP S A ℝ} (hM : M.Stochastic) :
    ∃ (π : S → A) (γ₀ : ℝ) (h₀ : 0 ≤ γ₀), γ₀ < 1 ∧
      ∀ (γ : ℝ) (hγ : γ₀ < γ) (hγ1 : γ < 1) (σ : S → A),
        policyValue M γ hM (h₀.trans hγ.le) hγ1 σ ≤ policyValue M γ hM (h₀.trans hγ.le) hγ1 π := by
  obtain ⟨π, γ₀, h₀, h₁, hπ⟩ := exists_blackwell_optimal_policy hM
  refine ⟨π, γ₀, h₀, h₁, ?_⟩
  intro γ hγ hγ1 σ
  rw [hπ γ hγ hγ1]
  exact policyValue_le_optimalValue hM _ _ σ

end CSLibExtTest.Algorithms.Lean.MDP.BlackwellOptimalityTests
