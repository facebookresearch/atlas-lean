/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ConcaveUtility
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! # Tests for `CSLibExt.Algorithms.Lean.MDP.ConcaveUtility` -/

namespace CSLibExtTest.Algorithms.Lean.MDP.ConcaveUtility

open Finset Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.ConcaveUtility

-- Test section: for a linear utility `F d = ∑ p, g p * d p` and the constant reward field `g`, a
-- policy maximizes `F` over the occupancies exactly when it is optimal from `w` for the reward
-- `g`, that is, an optimal policy of the ordinary process with reward `g`.
example {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    (g : S × A → ℝ) (π : S → A → ℝ) (hπ : IsRowStochastic π) :
    IsMaxOn (fun d => ∑ p, g p * d p) (occupancySet M γ hM hγ0 hγ1 w)
        (occupancy M γ hM hγ0 hγ1 π hπ w) ↔
      ∀ π' (hπ' : IsRowStochastic π'),
        ∑ s, w s * stochPolicyValue (withReward M g) γ hM hγ0 hγ1 π' hπ' s ≤
          ∑ s, w s * stochPolicyValue (withReward M g) γ hM hγ0 hγ1 π hπ s := by
  let L : (S × A → ℝ) →L[ℝ] ℝ := ∑ p, g p • ContinuousLinearMap.proj p
  have hL : ∀ v, L v = ∑ p, g p * v p := fun v => by simp [L]
  have hF : (fun d : S × A → ℝ => ∑ p, g p * d p) = L := funext fun v => (hL v).symm
  have hg : IsGradientWithin (fun d => ∑ p, g p * d p) (occupancySet M γ hM hγ0 hγ1 w)
      (occupancy M γ hM hγ0 hγ1 π hπ w) g :=
    ⟨L, by rw [hF]; exact L.hasFDerivAt.hasFDerivWithinAt, hL⟩
  have hconc : ConcaveOn ℝ (occupancySet M γ hM hγ0 hγ1 w) (fun d => ∑ p, g p * d p) := by
    rw [hF]
    exact L.toLinearMap.concaveOn (convex_occupancySet hM hγ0 hγ1 hw)
  have h := (concaveUtility_isRewardFieldEquilibrium hM hγ0 hγ1 hw (fun d => ∑ p, g p * d p)
    (fun _ => g)).1 π hπ hg
  exact ⟨fun hmax => h.1 hmax.isLocalMaxOn, h.2 hconc⟩

/-! ### One state and two actions -/

-- The process with one state, two actions, zero reward and the only possible transition.
private def oneState : MDP Unit (Fin 2) ℝ := ⟨fun _ _ => 0, fun _ _ _ => 1⟩

private theorem oneState_stochastic : oneState.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [oneState]⟩

private theorem half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num

private theorem half_lt_one : (1 / 2 : ℝ) < 1 := by norm_num

-- With one state and unit weight, the occupancy of a policy is the policy itself.
private theorem occupancy_oneState (π : Unit → Fin 2 → ℝ) (hπ : IsRowStochastic π) (p) :
    occupancy oneState (1 / 2) oneState_stochastic half_nonneg half_lt_one π hπ (fun _ => 1) p =
      π p.1 p.2 := by
  have h := sum_chainOccupancy (isRowStochastic_stateKernel oneState_stochastic hπ) half_nonneg
    half_lt_one (μ := fun _ => (1 : ℝ)) (by simp)
  rw [Fintype.sum_unique] at h
  simp only [occupancy, h, one_mul]

-- The reward field of `F d = -∑ p, d p ^ 2`, its gradient `d ↦ -2 d`.
private def quadField : (Unit × Fin 2 → ℝ) → Unit × Fin 2 → ℝ := fun d p => -2 * d p

private theorem isRowStochastic_uniform :
    IsRowStochastic fun (_ : Unit) (_ : Fin 2) => (1 / 2 : ℝ) :=
  ⟨fun _ _ => half_nonneg, fun _ => by norm_num [Fin.sum_univ_two]⟩

-- Test section: every mean-field equilibrium for the gradient field of `-∑ p, d p ^ 2` is the
-- uniform policy.
theorem eq_uniform_of_isRewardFieldEquilibrium (π : Unit → Fin 2 → ℝ) (hπ : IsRowStochastic π)
    (h : IsRewardFieldEquilibrium oneState (1 / 2) oneState_stochastic half_nonneg half_lt_one
      (fun _ => 1) quadField π hπ) :
    π = fun _ _ => 1 / 2 := by
  rw [isRewardFieldEquilibrium_iff] at h
  have h0 := h (detPolicy fun _ => 0) (isRowStochastic_detPolicy _)
  have h1 := h (detPolicy fun _ => 1) (isRowStochastic_detPolicy _)
  simp only [occupancy_oneState, quadField, Fintype.sum_prod_type, Fintype.sum_unique,
    Fin.sum_univ_two, detPolicy] at h0 h1
  have hs := hπ.2 ()
  rw [Fin.sum_univ_two] at hs
  have hp0 := hπ.1 () 0
  have hp1 := hπ.1 () 1
  norm_num at h0 h1
  have e0 : π () 0 = 1 / 2 := by nlinarith
  have e1 : π () 1 = 1 / 2 := by linarith
  funext u a
  fin_cases a
  · exact e0
  · exact e1

-- Test section: the uniform policy is a mean-field equilibrium for that field.
example : IsRewardFieldEquilibrium oneState (1 / 2) oneState_stochastic half_nonneg half_lt_one
    (fun _ => 1) quadField _ isRowStochastic_uniform := by
  rw [isRewardFieldEquilibrium_iff]
  intro π' hπ'
  have hs := hπ'.2 ()
  rw [Fin.sum_univ_two] at hs
  simp only [occupancy_oneState, quadField, Fintype.sum_prod_type, Fintype.sum_unique,
    Fin.sum_univ_two]
  linarith

-- Test section: no deterministic policy is a mean-field equilibrium for that field.
example (a : Fin 2) :
    ¬ IsRewardFieldEquilibrium oneState (1 / 2) oneState_stochastic half_nonneg half_lt_one
      (fun _ => 1) quadField (detPolicy fun _ => a) (isRowStochastic_detPolicy _) := by
  intro h
  have := congrFun (congrFun (eq_uniform_of_isRewardFieldEquilibrium _ _ h) ()) a
  simp [detPolicy] at this

end CSLibExtTest.Algorithms.Lean.MDP.ConcaveUtility
