/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIterationLp
import Mathlib.Tactic

/-!
# Tests for the weighted `L_p` bounds of approximate policy iteration

* One state and two actions earning `0` and `1`, with `γ = 0`, and the policies that always play
  the action earning `0`: the loss of each step is `1`, and the first bound at `K = 1` is `1`,
  the exact value of `‖V* - V^{π_1}‖_{p,ν}`. So that bound is attained.
* A finite future-distribution coefficient (`futureDistributionCoefficient`) at a positive time is
  an admissible coefficient `c_m` of the second theorem.
-/

open scoped ENNReal
open Cslib.Algorithms.Lean.MarkovDecision Convexity Finset

namespace CSLibExtTest.Algorithms.Lean.MDP.ApproximatePolicyIterationLpTests

/-! ### One state and two actions -/

/-- One state and two actions: action `0` earns `0`, action `1` earns `1`. -/
noncomputable def twoArms : MDP Unit (Fin 2) ℝ where
  reward _ a := if a = 1 then 1 else 0
  prob _ _ _ := 1

theorem twoArms_stochastic : twoArms.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [twoArms]⟩

/-- The point mass on the only state. -/
noncomputable def pt : StdSimplex ℝ Unit := StdSimplex.single ()

theorem pt_weights (s : Unit) : pt.weights s = 1 := by
  simp [pt, StdSimplex.weights_single]

theorem policyValue_zero :
    policyValue twoArms 0 twoArms_stochastic le_rfl zero_lt_one (fun _ => 0) = fun _ => 0 :=
  (eq_policyValue_of_policyBellman_eq twoArms_stochastic le_rfl zero_lt_one _
    (funext fun s => by simp [policyBellman, qValue, twoArms])).symm

theorem bellman_zero : bellman twoArms 0 (fun _ => 0) = fun _ => 1 := by
  funext s
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
  · simp only [qValue, twoArms]
    split_ifs <;> norm_num
  · refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (Finset.mem_univ (1 : Fin 2)))
    simp [qValue, twoArms]

theorem optimalValue_eq :
    optimalValue twoArms 0 twoArms_stochastic le_rfl zero_lt_one = fun _ => 1 := by
  refine (eq_optimalValue_of_bellman_eq twoArms_stochastic le_rfl zero_lt_one ?_).symm
  funext s
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
  · simp only [qValue, twoArms]
    split_ifs <;> norm_num
  · refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (Finset.mem_univ (1 : Fin 2)))
    simp [qValue, twoArms]

-- With `γ = 0`, the bound of the first theorem at `K = 1` is `1`, and so is the loss.
example {p : ℝ} (hp : 1 ≤ p) :
    let d := (∑ s, pt.weights s *
      |optimalValue twoArms 0 twoArms_stochastic le_rfl zero_lt_one s -
        policyValue twoArms 0 twoArms_stochastic le_rfl zero_lt_one (fun _ => 0) s| ^ p) ^ (1 / p)
    let B := (1 : ℝ) ^ (1 / p) * 1 / (1 - 0) ^ 2 + (0 : ℝ) ^ 1 *
      dist (optimalValue twoArms 0 twoArms_stochastic le_rfl zero_lt_one)
        (policyValue twoArms 0 twoArms_stochastic le_rfl zero_lt_one (fun _ => 0))
    d = 1 ∧ B = 1 ∧ d ≤ B := by
  intro d B
  have hd : d = 1 := by
    simp [d, optimalValue_eq, policyValue_zero]
  have hB : B = 1 := by simp [B]
  refine ⟨hd, hB, ?_⟩
  have hfw : ∀ m (σ : Fin m → Unit → Fin 2) (y : Unit),
      futureStateWeights twoArms pt m σ y ≤ 1 * (fun _ => (1 : ℝ)) y := fun m σ y => by
    have h := (futureStateWeights_stochastic twoArms_stochastic pt m σ).2
    rw [Fintype.sum_unique] at h
    rw [Subsingleton.elim y default, h]
    norm_num
  have hC : ∀ N, (1 - (0 : ℝ)) ^ 2 * ∑ m ∈ range N, ((m : ℝ) + 1) * 0 ^ m * (fun _ => 1) m ≤ 1 :=
    fun N => by
      cases N with
      | zero => simp
      | succ n => simp [sum_range_succ']
  have h := (lp_optimalValue_sub_policyValue_le_of_greedyLoss twoArms_stochastic le_rfl
    zero_lt_one hp pt (μ := fun _ => 1) (fun _ => zero_le_one) hfw hC (fun _ _ => 0) 0
    (ε := 1) fun k _ => by
      rw [policyValue_zero, bellman_zero]
      simp [policyBellman, qValue, twoArms]).1 1
  exact h

/-! ### Main's future-distribution coefficient -/

-- At a positive time, a finite future-distribution coefficient of `ν` against `μ` bounds the
-- moved weights as required of `c_m` in the second theorem.
example {S A : Type*} [Fintype S] (M : MDP S A ℝ) (hM : M.Stochastic) (ν μ : StdSimplex ℝ S)
    (m : ℕ) (hfin : futureDistributionCoefficient M ν μ (m + 1) ≠ ∞)
    (σ : Fin (m + 1) → S → A) (y : S) :
    futureStateWeights M ν (m + 1) σ y ≤
      (futureDistributionCoefficient M ν μ (m + 1)).toReal * μ.weights y := by
  have h := futureWeightRatio_le_coefficient M ν μ m σ y
  have hw := (futureStateWeights_stochastic hM ν (m + 1) σ).1 y
  rcases (μ.weights_nonneg y).eq_or_lt with hq | hq
  · rw [← hq, mul_zero]
    by_contra hpos
    rw [← hq, futureWeightRatio_zero_right_of_pos (lt_of_not_ge hpos)] at h
    exact hfin (top_unique h)
  · rwa [futureWeightRatio, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hq).ne'
      ENNReal.ofReal_ne_top, ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hq.le] at h

end CSLibExtTest.Algorithms.Lean.MDP.ApproximatePolicyIterationLpTests
