/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.GenerativeModelPlanning
import Mathlib.Tactic

/-!
# Tests for the variance-aware generative-model bound

* One state with reward `r ∈ [0, 1]`: `Q* = r / (1 - γ)`, and the empirical model of any `n ≥ 1`
  samples has the same optimal action values, by the bound with `c = d = 0`.
* Two states with one action, rewards `1` and `0`, `γ = 3/5`, true rows `(1/2, 1/2)` and the
  empirical rows `(3/4, 1/4)` of four samples: `Q* = (7/4, 3/4)`, `Q̂* = (17/8, 9/8)`, and the
  deviation `|(P - P̂) V*| = 1/4`. With `c = 0` and `d = 1/4` the bound `γ d / (1 - γ) = 3/8` is
  attained.
* The sample size `n = 16 L / (ε² (1 - γ)³)` with `γ = 1/2` and `ε = 1`, that is `n = 128 L`,
  gives the bound `2 √(L / (n (1 - γ)³)) + 8 γ L / (n (1 - γ)²) = 5/8 ≤ ε`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.GenerativeModelPlanning

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex

/-! ### One state -/

private def oneState (r : ℝ) : MDP Unit Unit ℝ where
  reward _ _ := r
  prob _ _ _ := 1

private theorem oneState_stochastic (r : ℝ) : (oneState r).Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [oneState]⟩

-- With one state, `Q* = r / (1 - γ)`.
example {r γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optimalQ (oneState r) γ (oneState_stochastic r) hγ0 hγ1 = fun _ => r / (1 - γ) := by
  refine (eq_optimalQ_of_qBellman_eq (oneState_stochastic r) hγ0 hγ1 ?_).symm
  funext p
  obtain ⟨s, a⟩ := p
  rw [qBellman_apply]
  have h1γ : (1 - γ) ≠ 0 := by linarith
  simp only [oneState, Finset.univ_unique, Finset.sup'_singleton, Finset.sum_singleton, one_mul]
  field_simp
  ring

-- With one state, the empirical model of `n ≥ 1` samples has the same optimal action values.
example {r γ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {n : ℕ} (hn : 0 < n)
    (x : Unit → Unit → Fin n → Unit) :
    optimalQ (empiricalMDP (oneState r) x) γ (empiricalMDP_stochastic (oneState r) x hn) hγ0
      hγ1 = optimalQ (oneState r) γ (oneState_stochastic r) hγ0 hγ1 := by
  have hM' := empiricalMDP_stochastic (oneState r) x hn
  have hrow : ∀ s a y, (empiricalMDP (oneState r) x).prob s a y = 1 := fun s a y => by
    have := hM'.2 s a
    simpa using this
  have h := norm_optimalQ_sub_optimalQ_le_of_variance (oneState_stochastic r) hM' hγ0 hγ1 rfl
    (fun _ _ => ⟨hr0, hr1⟩) le_rfl le_rfl (by linarith) (fun s a => by
      simp only [hrow]
      simp [oneState])
  have h0 : ‖optimalQ (empiricalMDP (oneState r) x) γ hM' hγ0 hγ1 -
      optimalQ (oneState r) γ (oneState_stochastic r) hγ0 hγ1‖ = 0 := by
    refine le_antisymm (h.trans (le_of_eq ?_)) (norm_nonneg _)
    simp
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

/-! ### Two states -/

-- Rewards `1` and `0`, and both rows `(1/2, 1/2)`.
private noncomputable def twoState : MDP (Fin 2) Unit ℝ where
  reward s _ := if s = 0 then 1 else 0
  prob _ _ _ := 1 / 2

private theorem twoState_stochastic : twoState.Stochastic :=
  ⟨fun _ _ _ => by norm_num [twoState], fun _ _ => by norm_num [twoState, Fin.sum_univ_two]⟩

-- Four samples in each row: three of state `0` and one of state `1`.
private def samples (_ : Fin 2) (_ : Unit) (i : Fin 4) : Fin 2 := if i = 3 then 1 else 0

private theorem empirical_rows (s : Fin 2) (a : Unit) :
    (empiricalMDP twoState samples).prob s a 0 = 3 / 4 ∧
      (empiricalMDP twoState samples).prob s a 1 = 1 / 4 := by
  constructor <;>
  norm_num [empiricalMDP, empFreq, samples, Finset.natCast_card_filter, Fin.sum_univ_four]

-- `γ = 3/5`: `Q* = (7/4, 3/4)`, `Q̂* = (17/8, 9/8)`, and the bound `3/8` with `c = 0` and
-- `d = 1/4` is attained.
example (h0 : (0 : ℝ) ≤ 3 / 5) (h1 : (3 / 5 : ℝ) < 1) :
    let hM' := empiricalMDP_stochastic twoState samples (by decide)
    ‖optimalQ (empiricalMDP twoState samples) (3 / 5) hM' h0 h1 -
        optimalQ twoState (3 / 5) twoState_stochastic h0 h1‖ = 3 / 8 ∧
      ‖optimalQ (empiricalMDP twoState samples) (3 / 5) hM' h0 h1 -
        optimalQ twoState (3 / 5) twoState_stochastic h0 h1‖ ≤
        (0 / 2 * Real.sqrt ((1 + 3 / 5) / (1 - 3 / 5)) + 3 / 5 * (1 / 4)) /
          (1 - 3 / 5 - 3 / 5 * 0) := by
  intro hM'
  have hQ : optimalQ twoState (3 / 5) twoState_stochastic h0 h1 =
      fun p => if p.1 = 0 then 7 / 4 else 3 / 4 := by
    refine (eq_optimalQ_of_qBellman_eq twoState_stochastic h0 h1 ?_).symm
    funext p
    obtain ⟨s, a⟩ := p
    rw [qBellman_apply]
    fin_cases s <;> norm_num [twoState, Fin.sum_univ_two]
  have hQ' : optimalQ (empiricalMDP twoState samples) (3 / 5) hM' h0 h1 =
      fun p => if p.1 = 0 then 17 / 8 else 9 / 8 := by
    refine (eq_optimalQ_of_qBellman_eq hM' h0 h1 ?_).symm
    funext p
    obtain ⟨s, a⟩ := p
    rw [qBellman_apply, Fin.sum_univ_two, (empirical_rows s a).1, (empirical_rows s a).2]
    fin_cases s <;> norm_num [empiricalMDP, twoState]
  have hdiff : optimalQ (empiricalMDP twoState samples) (3 / 5) hM' h0 h1 -
      optimalQ twoState (3 / 5) twoState_stochastic h0 h1 = fun _ => 3 / 8 := by
    rw [hQ, hQ']
    funext p
    simp only [Pi.sub_apply]
    split <;> norm_num
  refine ⟨by rw [hdiff, pi_norm_const]; norm_num, ?_⟩
  refine norm_optimalQ_sub_optimalQ_le_of_variance twoState_stochastic hM' h0 h1 rfl
    (fun s a => by simp only [twoState]; split <;> norm_num) le_rfl (by norm_num) (by norm_num)
    (fun s a => ?_)
  rw [hQ, Fin.sum_univ_two, (empirical_rows s a).1, (empirical_rows s a).2]
  simp only [qMax, Finset.univ_unique, Finset.sup'_singleton, twoState]
  norm_num

/-! ### The sample size -/

-- With `γ = 1/2`, `ε = 1` and `n = 128 L`, the bound is `5/8`.
example {L : ℝ} (hL : 0 < L) :
    2 * Real.sqrt (L / (128 * L * (1 - 1 / 2) ^ 3)) +
      8 * (1 / 2) * L / (128 * L * (1 - 1 / 2) ^ 2) = 5 / 8 ∧
    (16 * L / ((1 : ℝ) ^ 2 * (1 - 1 / 2) ^ 3) = 128 * L) := by
  have h1 : L / (128 * L * (1 - 1 / 2) ^ 3) = (1 / 4) ^ 2 := by field_simp; norm_num
  refine ⟨?_, by ring⟩
  rw [h1, Real.sqrt_sq (by norm_num)]
  field_simp
  norm_num

end CSLibExtTest.Algorithms.Lean.MDP.GenerativeModelPlanning
