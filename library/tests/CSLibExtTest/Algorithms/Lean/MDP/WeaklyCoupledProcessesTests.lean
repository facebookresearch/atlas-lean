/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.WeaklyCoupledProcesses

/-!
# Tests for the Lagrangian relaxation of weakly coupled processes

* One arm whose budget is at least every cost: the bound at price `0` is attained, and the joint
  optimal value is the optimal value of the arm.
* A static example: two arms with one state each, actions rest (cost `0`, reward `0`) and play
  (cost `1`, rewards `2` and `1`), budget `1`, discount `1/2`. At the price `1` (the second largest
  reward) playing the first arm and resting the second is optimal for each relaxed arm and
  respects the budget with equality, so the joint optimal value is `L^1 = 2 + 2 + 0 = 4`.
* The bound need not be attained: two identical arms with states ready (`0`) and dead (`1`), where
  playing a ready arm earns `1`, every other action earns `0` and every move leads to dead, with
  budget `1` and discount `1/2`. The joint optimal value from (ready, ready) is `1`, while
  `L^λ(ready, ready) ≥ 2λ + 2 (1 - λ) = 2` for every `λ ≥ 0`: the relaxation may play both arms.
-/

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.WeaklyCoupled

/-! ### One arm with a large budget -/

-- With one arm and a budget at least every cost, the joint optimal value is that of the arm.
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : Unit → MDP S A ℝ}
    {c : Unit → A → ℝ} {b γ : ℝ} (hM : ∀ i, (M i).Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hb : ∀ a, c () a ≤ b) [Nonempty (JointAction c b)] (s : Unit → S) :
    optimalValue (jointMDP M c b) γ (jointMDP_stochastic hM) hγ0 hγ1 s =
      optimalValue (relaxedMDP M c () 0) γ (relaxedMDP_stochastic c hM () 0) hγ0 hγ1 (s ()) := by
  set d : Unit → S → A := fun i ↦ greedy (relaxedMDP M c i 0) γ
    (optimalValue (relaxedMDP M c i 0) γ (relaxedMDP_stochastic c hM i 0) hγ0 hγ1)
  have hopt : ∀ i, policyValue (relaxedMDP M c i 0) γ (relaxedMDP_stochastic c hM i 0) hγ0 hγ1
      (d i) = optimalValue (relaxedMDP M c i 0) γ (relaxedMDP_stochastic c hM i 0) hγ0 hγ1 :=
    fun i ↦ policyValue_greedy (relaxedMDP_stochastic c hM i 0) hγ0 hγ1
  have hd : ∀ s : Unit → S, ∑ i, c i (d i (s i)) ≤ b := fun s ↦ by simpa using hb _
  have h := ((weaklyCoupled_lagrangian_bound hM hγ0 hγ1).2.2 0 le_rfl d hopt hd
    (fun h ↦ absurd h (lt_irrefl 0))).2
  rw [h, lagrangianBound]
  simp

/-! ### A static example -/

-- Two arms with one state; action `1` (play) costs `1` and earns `2` for arm `0`, `1` for arm `1`.
private noncomputable def staticArms : Fin 2 → MDP Unit (Fin 2) ℝ := fun i ↦
  ⟨fun _ a ↦ if a = 1 then (if i = 0 then 2 else 1) else 0, fun _ _ _ ↦ 1⟩

-- The cost of playing is `1`, of resting `0`.
private def playCost : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 1 then 1 else 0

-- The arms are stochastic.
private theorem staticArms_stochastic : ∀ i, (staticArms i).Stochastic :=
  fun i ↦ ⟨fun _ _ _ ↦ by simp [staticArms], fun _ _ ↦ by simp [staticArms]⟩

-- Resting both arms is admissible.
private instance : Nonempty (JointAction playCost 1) :=
  ⟨⟨fun _ ↦ 0, by simp [playCost]⟩⟩

-- The discount `1/2`.
private theorem half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num

-- The discount `1/2` is below `1`.
private theorem half_lt_one : (1 / 2 : ℝ) < 1 := by norm_num

-- If `V` is a supersolution of the optimal Bellman operator and solves the Bellman equation of a
-- policy, that policy has value `V` and is optimal.
private theorem policyValue_eq_optimalValue {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (d : S → A)
    (V : S → ℝ) (hfix : policyBellman M γ d V = V) (hsup : DiscountedLP.PrimalFeasible M γ V) :
    policyValue M γ hM hγ0 hγ1 d = V ∧ optimalValue M γ hM hγ0 hγ1 = V := by
  have hpv := (eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 d hfix).symm
  have hle := (DiscountedLP.isLeast_primalFeasible hM hγ0 hγ1).2 hsup
  have hge := policyValue_le_optimalValue hM hγ0 hγ1 d
  refine ⟨hpv, funext fun s ↦ le_antisymm (hle s) ?_⟩
  rw [← hpv]
  exact hge s

-- The joint optimal value of the static example is `4`.
example : optimalValue (jointMDP staticArms playCost 1) (1 / 2)
    (jointMDP_stochastic staticArms_stochastic) half_nonneg half_lt_one (fun _ ↦ ()) = 4 := by
  set d : Fin 2 → Unit → Fin 2 := fun i _ ↦ if i = 0 then 1 else 0
  -- The relaxed values at the price `1`: `2` for arm `0` (play) and `0` for arm `1` (rest).
  have hval : ∀ i, policyValue (relaxedMDP staticArms playCost i 1) (1 / 2)
      (relaxedMDP_stochastic playCost staticArms_stochastic i 1) half_nonneg half_lt_one (d i) =
        (fun _ ↦ if i = 0 then 2 else 0) ∧
      optimalValue (relaxedMDP staticArms playCost i 1) (1 / 2)
        (relaxedMDP_stochastic playCost staticArms_stochastic i 1) half_nonneg half_lt_one =
        (fun _ ↦ if i = 0 then 2 else 0) := by
    intro i
    refine policyValue_eq_optimalValue _ _ _ (d i) _ ?_ ?_
    · funext u
      fin_cases i <;>
        simp [policyBellman, qValue, relaxedMDP, staticArms, playCost, d]
    · intro u a
      fin_cases i <;> fin_cases a <;>
        simp [qValue, relaxedMDP, staticArms, playCost]
  have hopt : ∀ i, policyValue (relaxedMDP staticArms playCost i 1) (1 / 2)
      (relaxedMDP_stochastic playCost staticArms_stochastic i 1) half_nonneg half_lt_one (d i) =
      optimalValue (relaxedMDP staticArms playCost i 1) (1 / 2)
        (relaxedMDP_stochastic playCost staticArms_stochastic i 1) half_nonneg half_lt_one :=
    fun i ↦ (hval i).1.trans (hval i).2.symm
  have hcost : ∀ s : Fin 2 → Unit, ∑ i, playCost i (d i (s i)) = 1 := fun s ↦ by
    simp [playCost, d]
  have h := ((weaklyCoupled_lagrangian_bound staticArms_stochastic half_nonneg half_lt_one).2.2
    1 zero_le_one d hopt (fun s ↦ (hcost s).le) (fun _ ↦ hcost)).2
  rw [h, lagrangianBound, Fin.sum_univ_two, (hval 0).2, (hval 1).2]
  norm_num

/-! ### A gap -/

-- Two identical arms: state `0` (ready), `1` (dead); playing (action `1`) a ready arm earns `1`;
-- every move leads to dead.
private noncomputable def dyingArms : Fin 2 → MDP (Fin 2) (Fin 2) ℝ := fun _ ↦
  ⟨fun s a ↦ if s = 0 ∧ a = 1 then 1 else 0, fun _ _ s' ↦ if s' = 1 then 1 else 0⟩

-- The arms are stochastic.
private theorem dyingArms_stochastic : ∀ i, (dyingArms i).Stochastic :=
  fun i ↦ ⟨fun _ _ _ ↦ by simp only [dyingArms]; split_ifs <;> norm_num,
    fun _ _ ↦ by simp [dyingArms]⟩

-- The joint action values: the rewards of the ready arms played, then (dead, dead).
private theorem jointDying_qValue (V : (Fin 2 → Fin 2) → ℝ) (s : Fin 2 → Fin 2)
    (a : JointAction playCost 1) :
    qValue (jointMDP dyingArms playCost 1) (1 / 2) V s a =
      ∑ i, (if s i = 0 ∧ a.1 i = 1 then 1 else 0) + 1 / 2 * V fun _ ↦ 1 := by
  have hP : ∀ s' : Fin 2 → Fin 2, (jointMDP dyingArms playCost 1).prob s a s' =
      if s' = fun _ ↦ 1 then 1 else 0 := fun s' ↦ by
    simp only [jointMDP, dyingArms]
    split_ifs with h
    · subst h; simp
    · obtain ⟨i, hi⟩ : ∃ i, s' i ≠ 1 := not_forall.1 fun hc ↦ h (funext hc)
      exact prod_eq_zero (mem_univ i) (by simp [hi])
  simp only [qValue, hP, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

-- Every element of `Fin 2` is `0` or `1`.
private theorem fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

-- The joint optimal value from (ready, ready) is `1`, while the bound is at least `2`.
example : optimalValue (jointMDP dyingArms playCost 1) (1 / 2)
      (jointMDP_stochastic dyingArms_stochastic) half_nonneg half_lt_one (fun _ ↦ 0) = 1 ∧
    ∀ lam, 0 ≤ lam → 2 ≤ lagrangianBound dyingArms playCost dyingArms_stochastic half_nonneg
      half_lt_one 1 lam (fun _ ↦ 0) := by
  set V := optimalValue (jointMDP dyingArms playCost 1) (1 / 2)
    (jointMDP_stochastic dyingArms_stochastic) half_nonneg half_lt_one
  have hq : ∀ s a, qValue (jointMDP dyingArms playCost 1) (1 / 2) V s a ≤ V s :=
    (DiscountedLP.isLeast_primalFeasible (jointMDP_stochastic dyingArms_stochastic)
      half_nonneg half_lt_one).1
  constructor
  · -- Upper bound: `1` if some arm is ready, else `0`, is a supersolution.
    have hsup : DiscountedLP.PrimalFeasible (jointMDP dyingArms playCost 1) (1 / 2)
        (fun s ↦ if s 0 = 0 ∨ s 1 = 0 then 1 else 0) := by
      rintro s ⟨a, ha⟩
      rw [jointDying_qValue]
      simp only [playCost, Fin.sum_univ_two] at ha ⊢
      rcases fin_two_cases (s 0) with h0 | h0 <;> rcases fin_two_cases (s 1) with h1 | h1 <;>
        rcases fin_two_cases (a 0) with a0 | a0 <;> rcases fin_two_cases (a 1) with a1 | a1
      all_goals simp [h0, h1, a0, a1] at ha ⊢
      norm_num at ha
    have hle : V (fun _ ↦ 0) ≤ if (0 : Fin 2) = 0 ∨ (0 : Fin 2) = 0 then 1 else 0 :=
      (DiscountedLP.isLeast_primalFeasible (jointMDP_stochastic dyingArms_stochastic)
        half_nonneg half_lt_one).2 hsup (fun _ ↦ 0)
    simp only [true_or, ite_true] at hle
    -- Lower bound: play arm `0` now; `V(dead, dead) ≥ 0`.
    have hdead := hq (fun _ ↦ 1) ⟨fun _ ↦ 0, by simp [playCost]⟩
    have hplay := hq (fun _ ↦ 0) ⟨![1, 0], by rw [Fin.sum_univ_two]; norm_num [playCost]⟩
    rw [jointDying_qValue] at hdead hplay
    rw [Fin.sum_univ_two] at hplay
    simp at hdead hplay
    linarith
  · -- Each relaxed arm has `W^λ(ready) ≥ 1 - λ`, so `L^λ ≥ 2 λ + 2 (1 - λ) = 2`.
    intro lam hlam
    set W := fun i ↦ optimalValue (relaxedMDP dyingArms playCost i lam) (1 / 2)
      (relaxedMDP_stochastic playCost dyingArms_stochastic i lam) half_nonneg half_lt_one
    have hW : ∀ i, 1 - lam ≤ W i 0 := by
      intro i
      have hq' : ∀ s a, qValue (relaxedMDP dyingArms playCost i lam) (1 / 2) (W i) s a ≤ W i s :=
        (DiscountedLP.isLeast_primalFeasible
          (relaxedMDP_stochastic playCost dyingArms_stochastic i lam) half_nonneg half_lt_one).1
      have hd := hq' 1 0
      have hr := hq' 0 1
      simp [qValue, relaxedMDP, dyingArms, playCost] at hd hr
      linarith
    have hL : lagrangianBound dyingArms playCost dyingArms_stochastic half_nonneg half_lt_one 1
        lam (fun _ ↦ 0) = lam * 1 / (1 - 1 / 2) + (W 0 0 + W 1 0) := by
      rw [lagrangianBound, Fin.sum_univ_two]
    rw [hL]
    have h0 := hW 0
    have h1 := hW 1
    have : lam * 1 / (1 - 1 / 2) = 2 * lam := by ring
    rw [this]
    linarith

end Cslib.Algorithms.Lean.MarkovDecision.WeaklyCoupled
