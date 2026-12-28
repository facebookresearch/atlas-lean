/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.DiscountedAverageReward

/-!
# Tests for the comparison of discounted values and the average reward

* One state, one action and reward `g₀`: every solution `(g₀, c)` of the average-reward optimality
  equation has a constant `h`, the bounds of the first item coincide and force
  `V*_γ = g₀ / (1 - γ)`, and the mean rewards of the only policy are at least `g₀`.
* Two states visited in turn, with rewards `1` and `0`: `g = 1/2`, `h = (1/4, -1/4)` and
  `V*_γ = (1, γ) / (1 - γ²)`; the first item gives the 4 expected inequalities, and at `γ = 0`
  the span of `V*_γ` is twice that of `h`, so the factor `2` of the first item is attained.
* A detour: in state `0`, one action stays and pays `1/2`, the other pays `0` and moves to state
  `1`, which pays `1` forever. Then `g = 1` and `h = (0, 1)`. At `γ = 1/4` the policy greedy for
  `h` is strictly worse than the optimal value, and the optimal policy, which stays, has mean
  rewards `1/2 ≠ g`: the second and the last statement are not vacuous.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.DiscountedAverageReward

open Cslib.Algorithms.Lean.MarkovDecision

/-! ### One state -/

/-- One state and one action with reward `g₀`. -/
def single (g₀ : ℝ) : MDP Unit Unit ℝ := ⟨fun _ _ => g₀, fun _ _ _ => 1⟩

theorem single_stochastic (g₀ : ℝ) : (single g₀).Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [single]⟩

theorem single_isACOE (g₀ c : ℝ) : IsACOE (single g₀) g₀ (fun _ => c) := fun _ => by
  simp [bellman, qValue, single]

/-- The bounds coincide: the optimal discounted value is `g₀ / (1 - γ)`, and the only policy has
mean rewards at least `g₀`. -/
example (g₀ c : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optimalValue (single g₀) γ (single_stochastic g₀) hγ0 hγ1 () = g₀ / (1 - γ) ∧
      ∀ N : ℕ, 1 ≤ N →
        g₀ ≤ meanReward (single g₀) (single_stochastic g₀)
          (HistoryPolicy.ofStationary id) () N := by
  obtain ⟨⟨h1, -⟩, -, h3⟩ :=
    optimalValue_comparison (single_stochastic g₀) (single_isACOE g₀ c) hγ0 hγ1
  have hopt : policyValue (single g₀) γ (single_stochastic g₀) hγ0 hγ1 id =
      optimalValue (single g₀) γ (single_stochastic g₀) hγ0 hγ1 := by
    rw [show (id : Unit → Unit) = greedy (single g₀) γ
      (optimalValue (single g₀) γ (single_stochastic g₀) hγ0 hγ1) from Subsingleton.elim _ _]
    exact policyValue_greedy _ hγ0 hγ1
  obtain ⟨hlo, hhi⟩ := h1 ()
  simp only [ciSup_const, ciInf_const, add_sub_cancel_right] at hlo hhi
  refine ⟨le_antisymm hhi hlo, fun N hN => ?_⟩
  have := (h3 id hopt ()).1 N hN
  simpa using this

/-! ### Two states visited in turn -/

/-- Two states visited in turn, with rewards `1` in state `0` and `0` in state `1`. -/
noncomputable def cycle : MDP (Fin 2) Unit ℝ :=
  ⟨fun s _ => if s = 0 then 1 else 0, fun s _ s' => if s' = s then 0 else 1⟩

theorem cycle_stochastic : cycle.Stochastic :=
  ⟨fun s _ s' => by simp only [cycle]; split_ifs <;> norm_num,
    fun s _ => by fin_cases s <;> simp [cycle, Fin.sum_univ_two]⟩

/-- The bias `(1/4, -1/4)`. -/
noncomputable def bias : Fin 2 → ℝ := ![1 / 4, -1 / 4]

theorem cycle_isACOE : IsACOE cycle (1 / 2) bias := fun s => by
  fin_cases s <;> norm_num [bellman, qValue, cycle, bias, Fin.sum_univ_two]

theorem iSup_bias : ⨆ s, bias s = 1 / 4 :=
  le_antisymm (ciSup_le fun s => by fin_cases s <;> norm_num [bias])
    (le_ciSup_of_le (Finite.bddAbove_range _) 0 (by simp [bias]))

theorem iInf_bias : ⨅ s, bias s = -1 / 4 :=
  le_antisymm (ciInf_le_of_le (Finite.bddBelow_range _) 1 (by simp [bias]))
    (le_ciInf fun s => by fin_cases s <;> norm_num [bias])

/-- The optimal discounted value of the cycle is `(1, γ) / (1 - γ²)`. -/
theorem optimalValue_cycle {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optimalValue cycle γ cycle_stochastic hγ0 hγ1 = ![1 / (1 - γ ^ 2), γ / (1 - γ ^ 2)] := by
  have hd : 1 - γ ^ 2 ≠ 0 := by nlinarith
  refine (eq_optimalValue_of_bellman_eq _ hγ0 hγ1 (funext fun s => ?_)).symm
  fin_cases s
  · simp [bellman, qValue, cycle, Fin.sum_univ_two]
    field_simp
    ring
  · simp [bellman, qValue, cycle, Fin.sum_univ_two]
    field_simp

/-- The first item on the cycle, at both states. -/
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    1 / 2 / (1 - γ) ≤ 1 / (1 - γ ^ 2) ∧ 1 / (1 - γ ^ 2) ≤ 1 / 2 / (1 - γ) + 1 / 2 ∧
      1 / 2 / (1 - γ) - 1 / 2 ≤ γ / (1 - γ ^ 2) ∧ γ / (1 - γ ^ 2) ≤ 1 / 2 / (1 - γ) := by
  have h := (optimalValue_comparison cycle_stochastic cycle_isACOE hγ0 hγ1).1.1
  obtain ⟨h0l, h0u⟩ := h 0
  obtain ⟨h1l, h1u⟩ := h 1
  simp only [iSup_bias, iInf_bias, optimalValue_cycle] at h0l h0u h1l h1u
  simp only [bias, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h0l h0u h1l h1u
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- At `γ = 0` the optimal value of the cycle is `(1, 0)`: its span `1` is twice the span `1/2`
of the bias. -/
example : (⨆ s, optimalValue cycle 0 cycle_stochastic le_rfl zero_lt_one s) -
    (⨅ s, optimalValue cycle 0 cycle_stochastic le_rfl zero_lt_one s) =
      2 * ((⨆ s, bias s) - ⨅ s, bias s) := by
  have hV : optimalValue cycle 0 cycle_stochastic le_rfl zero_lt_one = ![1, 0] := by
    rw [optimalValue_cycle]
    norm_num
  have hsup : ⨆ s, (![1, 0] : Fin 2 → ℝ) s = 1 :=
    le_antisymm (ciSup_le fun s => by fin_cases s <;> norm_num)
      (le_ciSup_of_le (Finite.bddAbove_range _) 0 (by simp))
  have hinf : ⨅ s, (![1, 0] : Fin 2 → ℝ) s = 0 :=
    le_antisymm (ciInf_le_of_le (Finite.bddBelow_range _) 1 (by simp))
      (le_ciInf fun s => by fin_cases s <;> norm_num)
  rw [hV, hsup, hinf, iSup_bias, iInf_bias]
  norm_num

/-! ### A detour -/

/-- In state `0`, action `false` stays and pays `1/2`, and action `true` pays `0` and moves to
state `1`, which pays `1` and stays there under both actions. -/
noncomputable def detour : MDP (Fin 2) Bool ℝ :=
  ⟨fun s a => if s = 0 then (if a then 0 else 1 / 2) else 1,
    fun s a => if s = 0 ∧ a = false then ![1, 0] else ![0, 1]⟩

theorem detour_stochastic : detour.Stochastic :=
  ⟨fun s a s' => by fin_cases s <;> cases a <;> fin_cases s' <;> simp [detour],
    fun s a => by fin_cases s <;> cases a <;> simp [detour]⟩

/-- The maximum over the two actions. -/
theorem sup'_bool (f : Bool → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f false) (f true) :=
  le_antisymm (Finset.sup'_le _ _ fun a _ => by cases a <;> simp)
    (max_le (Finset.le_sup' f (Finset.mem_univ _)) (Finset.le_sup' f (Finset.mem_univ _)))

/-- The bias `(0, 1)`. -/
noncomputable def detourBias : Fin 2 → ℝ := ![0, 1]

theorem detour_isACOE : IsACOE detour 1 detourBias := fun s => by
  fin_cases s <;> norm_num [bellman, sup'_bool, qValue, detour, detourBias, Fin.sum_univ_two]

theorem detour_isGreedySelector : IsGreedySelector detour detourBias fun _ => true := fun s => by
  fin_cases s <;> norm_num [bellman, sup'_bool, qValue, detour, detourBias, Fin.sum_univ_two]

theorem optimalValue_detour :
    optimalValue detour (1 / 4) detour_stochastic (by norm_num) (by norm_num) = ![2 / 3, 4 / 3] :=
  (eq_optimalValue_of_bellman_eq _ _ _ (funext fun s => by
    fin_cases s <;> norm_num [bellman, sup'_bool, qValue, detour, Fin.sum_univ_two])).symm

theorem policyValue_detour (a : Bool) :
    policyValue detour (1 / 4) detour_stochastic (by norm_num) (by norm_num) (fun _ => a) =
      ![if a then 1 / 3 else 2 / 3, 4 / 3] :=
  (eq_policyValue_of_policyBellman_eq _ _ _ _ (funext fun s => by
    fin_cases s <;> cases a <;> norm_num [policyBellman, qValue, detour, Fin.sum_univ_two])).symm

/-- At `γ = 1/4` the policy greedy for the bias loses `1/3` in state `0`, within the span `1` of
the bias. -/
example : 0 < optimalValue detour (1 / 4) detour_stochastic (by norm_num) (by norm_num) 0 -
      policyValue detour (1 / 4) detour_stochastic (by norm_num) (by norm_num) (fun _ => true) 0 ∧
    optimalValue detour (1 / 4) detour_stochastic (by norm_num) (by norm_num) 0 ≤
      policyValue detour (1 / 4) detour_stochastic (by norm_num) (by norm_num) (fun _ => true) 0 +
        ((⨆ s, detourBias s) - ⨅ s, detourBias s) := by
  refine ⟨?_, ((optimalValue_comparison detour_stochastic detour_isACOE (γ := 1 / 4)
    (by norm_num) (by norm_num)).2.1 _ detour_isGreedySelector 0).2.2⟩
  rw [optimalValue_detour, policyValue_detour]
  norm_num

/-- At `γ = 1/4` the policy that stays is optimal, and its mean rewards from state `0` are
`1/2`, not `g = 1`. -/
example : policyValue detour (1 / 4) detour_stochastic (by norm_num) (by norm_num)
      (fun _ => false) = optimalValue detour (1 / 4) detour_stochastic (by norm_num) (by norm_num) ∧
    ∀ N : ℕ, 1 ≤ N → meanReward detour detour_stochastic
      (HistoryPolicy.ofStationary fun _ => false) 0 N = 1 / 2 := by
  refine ⟨by rw [policyValue_detour, optimalValue_detour]; norm_num, fun N hN => ?_⟩
  have hP : transitionMatrix detour (fun _ => false) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [transitionMatrix, detour]
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [show meanReward detour detour_stochastic (HistoryPolicy.ofStationary fun _ => false) 0 N =
      detour.tStepReturn (fun _ => false) 0 N by
    rw [MDP.tStepReturn_eq_truncatedDiscountedValue_div detour_stochastic,
      HistoryPolicy.truncatedDiscountedValue_eq_sum]
    simp only [meanReward, one_pow, one_mul],
    MDP.tStepReturn_eq_inv_mul_sum detour_stochastic, hP]
  simp [detour]
  field_simp

end CSLibExtTest.Algorithms.Lean.MDP.DiscountedAverageReward
