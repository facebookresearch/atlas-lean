/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.SwitchingPolicyImprovement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for policy improvement over policies with modes

* With one mode that never changes and a deterministic policy, the second theorem gives the policy
  improvement theorem.
* An exact process with four states, two actions and discount `1/2`. Mode `0` plays action `0`
  and moves to mode `1` with probability `1/2` after each step; mode `1` plays action `1`
  forever. The greedy policy for the larger of the two action values is strictly better than both
  modes in every state; the greedy policy for the action values of mode `0` alone is worse than
  mode `0` in state `3`.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.SwitchingPolicyImprovement

/-! ### One mode: the policy improvement theorem -/

/-- **Policy improvement as a special case.** In a finite stochastic decision process with actions
and `0 ≤ γ < 1`, a single mode following `π` has its action values; a policy greedy for them is at
least as good as `π`. -/
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq A] {M : MDP S A ℝ}
    {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A) :
    policyValue M γ hM hγ0 hγ1 π ≤ policyValue M γ hM hγ0 hγ1 (improve hM hγ0 hγ1 π) := by
  set V := policyValue M γ hM hγ0 hγ1 π
  have hdet : ∀ (y : S) (f : A → ℝ), ∑ b, detPolicy π y b * f b = f (π y) := by
    intro y f
    simp [detPolicy, ite_mul]
  have hsup : ∀ f : Unit → ℝ, univ.sup' univ_nonempty f = f () := fun f =>
    le_antisymm (sup'_le _ _ fun i _ => le_of_eq (congrArg f (Subsingleton.elim i ())))
      (le_sup' f (mem_univ ()))
  have h := modeSwitching_policyImprovement (I := Unit) hM hγ0 hγ1 (fun _ => detPolicy π)
    (fun _ => isRowStochastic_detPolicy π) (fun _ _ _ _ _ => 1) (fun _ _ _ _ _ => zero_le_one)
    (fun _ _ _ _ => by simp) (fun _ p => qValue M γ V p.1 p.2) (fun _ s a => le_of_eq ?_)
    (improve hM hγ0 hγ1 π) (fun s a => ?_)
  · intro s
    have h2 := h.2.1 () s
    rwa [hdet, ← policyBellman, policyBellman_policyValue] at h2
  · simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, hdet]
    rw [qValue]
    congr 2
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← policyBellman, policyBellman_policyValue]
  · rw [hsup, hsup, improve]
    have hg := congrFun (policyBellman_greedy (M := M) (γ := γ) V) s
    rw [policyBellman] at hg
    rw [hg, bellman]
    exact le_sup' _ (mem_univ a)

/-! ### An exact process with a policy that switches at random times -/

/-- The transitions of the example: action `a` leads from state `s` to state `T s a`. -/
def T : Fin 4 → Fin 2 → Fin 4 := ![![1, 0], ![2, 0], ![1, 0], ![3, 2]]

/-- The process of the example, with deterministic transitions. -/
noncomputable def ex : MDP (Fin 4) (Fin 2) ℝ where
  reward := ![![4, 2], ![0, 1], ![0, 4], ![2, 2]]
  prob s a y := if y = T s a then 1 else 0

theorem ex_stochastic : ex.Stochastic :=
  ⟨fun s a y => by simp only [ex]; split_ifs <;> norm_num, fun s a => by simp [ex]⟩

-- The action value of the example, with its deterministic transitions.
theorem qValue_ex (γ : ℝ) (V : Fin 4 → ℝ) (s : Fin 4) (a : Fin 2) :
    qValue ex γ V s a = ex.reward s a + γ * V (T s a) := by
  simp [qValue, ex, ite_mul]

/-- Mode `m` plays action `m`. -/
noncomputable def πm : Fin 2 → Fin 4 → Fin 2 → ℝ := fun m _ a => if a = m then 1 else 0

/-- Mode `0` moves to each mode with probability `1/2`; mode `1` stays. -/
noncomputable def κm : Fin 2 → Fin 4 → Fin 2 → Fin 4 → Fin 2 → ℝ :=
  fun m _ _ _ j => if m = 0 then 1 / 2 else if j = 1 then 1 else 0

/-- The action values of the two modes. -/
noncomputable def Qm (m : Fin 2) (p : Fin 4 × Fin 2) : ℝ :=
  ![![![26 / 5, 43 / 10], ![9 / 5, 33 / 10], ![6 / 5, 63 / 10], ![13 / 3, 19 / 5]],
    ![![11 / 2, 4], ![3, 3], ![3 / 2, 6], ![9 / 2, 5]]] m p.1 p.2

theorem πm_stochastic : ∀ m, IsRowStochastic (πm m) := fun m =>
  ⟨fun _ a => by simp only [πm]; split_ifs <;> norm_num, fun _ => by simp [πm]⟩

theorem κm_nonneg : ∀ m s a y j, 0 ≤ κm m s a y j := by
  intro m s a y j
  simp only [κm]
  split_ifs <;> norm_num

theorem κm_sum : ∀ m s a y, ∑ j, κm m s a y j = 1 := by
  intro m s a y
  fin_cases m <;> norm_num [κm, Fin.sum_univ_two]

/-- The two modes have the action values `Qm`. -/
theorem Qm_eq : ∀ m s a, Qm m (s, a) = ex.reward s a + 1 / 2 *
    ∑ y, ex.prob s a y * ∑ j, κm m s a y j * ∑ b, πm j y b * Qm j (y, b) := by
  intro m s a
  simp only [ex, πm, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  fin_cases m <;> fin_cases s <;> fin_cases a <;>
    simp [κm, Qm, T, Fin.sum_univ_two] <;> norm_num

/-- **The action values of the modes are unique.** By the first theorem, every solution of the
system of the two modes is `Qm`. -/
example (Q : Fin 2 → Fin 4 × Fin 2 → ℝ) (hQ : ∀ m s a, Q m (s, a) = ex.reward s a + 1 / 2 *
    ∑ y, ex.prob s a y * ∑ j, κm m s a y j * ∑ b, πm j y b * Q j (y, b)) : Q = Qm :=
  (exists_unique_modeValues ex_stochastic (by norm_num) (by norm_num) πm πm_stochastic κm
    κm_nonneg κm_sum).unique hQ Qm_eq

-- The maximum over two modes.
theorem sup'_fin_two (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (sup'_le _ _ fun i _ => by fin_cases i <;> simp)
    (max_le (le_sup' f (mem_univ 0)) (le_sup' f (mem_univ 1)))

/-- The greedy policy for the larger of the two action values. -/
def σ : Fin 4 → Fin 2 := ![0, 1, 1, 1]

theorem policyValue_σ : policyValue ex (1 / 2) ex_stochastic (by norm_num) (by norm_num) σ =
    ![6, 4, 7, 11 / 2] := by
  refine (eq_policyValue_of_policyBellman_eq _ _ _ σ ?_).symm
  funext s
  rw [policyBellman, qValue_ex]
  fin_cases s <;> simp [ex, σ, T] <;> norm_num

/-- **Strict improvement over both modes.** The greedy policy for the larger of the two action
values is at least as good as both modes by the second theorem, and its values `6, 4, 7, 11/2`
exceed those of mode `0` (`26/5, 9/5, 6/5, 13/3`) and of mode `1` (`4, 3, 6, 5`) in every
state. -/
example : (∀ m s, ∑ a, πm m s a * Qm m (s, a) ≤
      policyValue ex (1 / 2) ex_stochastic (by norm_num) (by norm_num) σ s) ∧
    ∀ s, max (∑ a, πm 0 s a * Qm 0 (s, a)) (∑ a, πm 1 s a * Qm 1 (s, a)) <
      policyValue ex (1 / 2) ex_stochastic (by norm_num) (by norm_num) σ s := by
  have h := modeSwitching_policyImprovement ex_stochastic (by norm_num) (by norm_num) πm
    πm_stochastic κm κm_nonneg κm_sum Qm (fun m s a => (Qm_eq m s a).le) σ (fun s a => by
      rw [sup'_fin_two, sup'_fin_two]
      fin_cases s <;> fin_cases a <;> simp [Qm, σ] <;> norm_num)
  refine ⟨h.2.1, fun s => ?_⟩
  rw [policyValue_σ]
  fin_cases s <;> simp [πm, Qm] <;> norm_num

/-- The greedy policy for the action values of mode `0` alone. -/
def σ₀ : Fin 4 → Fin 2 := ![0, 1, 1, 0]

/-- **Omitting a reachable mode can break the guarantee.** The policy `σ₀` is greedy for the action
values of mode `0` alone, and its value in state `3` is `4`, less than the value `13/3` of
mode `0`. -/
example : (∀ s a, Qm 0 (s, a) ≤ Qm 0 (s, σ₀ s)) ∧
    policyValue ex (1 / 2) ex_stochastic (by norm_num) (by norm_num) σ₀ 3 <
      ∑ a, πm 0 3 a * Qm 0 (3, a) := by
  have hV : policyValue ex (1 / 2) ex_stochastic (by norm_num) (by norm_num) σ₀ =
      ![6, 4, 7, 4] := by
    refine (eq_policyValue_of_policyBellman_eq _ _ _ σ₀ ?_).symm
    funext s
    rw [policyBellman, qValue_ex]
    fin_cases s <;> simp [ex, σ₀, T] <;> norm_num
  refine ⟨fun s a => ?_, ?_⟩
  · fin_cases s <;> fin_cases a <;> simp [Qm, σ₀] <;> norm_num
  · rw [hV]
    simp [πm, Qm]
    norm_num

end CSLibExtTest.Algorithms.Lean.MDP.SwitchingPolicyImprovement
