/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ExpectedQLearning

/-!
# Tests for expected Q-learning

* Equality in `dist_optimalQ_le` for the Markov decision process with one state and one action,
  for every sequence of step sizes in `[0, 1]`.
* With the steps `1/(k+1)`, the error after `t ≥ 1` steps is at most `(t + 1) ^ (-(1 - γ))` times
  the initial error; with the rescaled steps, at most `1/(1 + (1 - γ) t)` times.
-/

@[expose] public section

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.ExpectedQLearning

namespace CSLibExtTest.Algorithms.Lean.MDP.ExpectedQLearning

/-- The Markov decision process with one state, one action and reward `c`. -/
def oneMDP (c : ℝ) : MDP Unit Unit ℝ := ⟨fun _ _ => c, fun _ _ _ => 1⟩

theorem oneMDP_stochastic (c : ℝ) : (oneMDP c).Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [oneMDP]⟩

/-- `Q*` of the one-state, one-action process is the constant `c / (1 - γ)`. -/
theorem optimalQ_oneMDP (c γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optimalQ (oneMDP c) γ (oneMDP_stochastic c) hγ0 hγ1 = fun _ => c / (1 - γ) := by
  have h1 : (1 : ℝ) - γ ≠ 0 := by linarith
  symm
  apply eq_optimalQ_of_qBellman_eq
  funext p
  obtain ⟨s, a⟩ := p
  rw [qBellman_apply]
  simp only [oneMDP, Finset.sup'_const, Finset.univ_unique, Finset.sum_singleton, one_mul]
  field_simp
  ring

/-- On functions of the single state-action pair, the supremum distance is the absolute
difference. -/
theorem dist_unit (R S : Unit × Unit → ℝ) : dist R S = |R ((), ()) - S ((), ())| := by
  rw [← Real.dist_eq]
  refine le_antisymm ((dist_pi_le_iff dist_nonneg).mpr fun p => ?_) (dist_le_pi_dist R S _)
  obtain ⟨⟨⟩, ⟨⟩⟩ := p
  exact le_rfl

/-- Equality in `dist_optimalQ_le`: for the Markov decision process with one state and one
action, every sequence of step sizes in `[0, 1]` attains the bound at every `t`. -/
example (c γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {α : ℕ → ℝ}
    (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) {Q : ℕ → Unit × Unit → ℝ}
    (hQ : ∀ k, Q (k + 1) = (1 - α k) • Q k + α k • qBellman (oneMDP c) γ (Q k)) (t : ℕ) :
    dist (Q t) (optimalQ (oneMDP c) γ (oneMDP_stochastic c) hγ0 hγ1) =
      (∏ k ∈ Finset.range t, (1 - (1 - γ) * α k)) *
        dist (Q 0) (optimalQ (oneMDP c) γ (oneMDP_stochastic c) hγ0 hγ1) := by
  have h1 : (1 : ℝ) - γ ≠ 0 := by linarith
  have herr : ∀ k, Q k ((), ()) - c / (1 - γ) =
      (∏ j ∈ Finset.range k, (1 - (1 - γ) * α j)) * (Q 0 ((), ()) - c / (1 - γ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := congrFun (hQ k) ((), ())
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, qBellman_apply] at h
      simp only [oneMDP, Finset.univ_unique, Finset.sup'_singleton, Finset.sum_singleton, one_mul,
        smul_eq_mul] at h
      change _ = (1 - α k) * Q k ((), ()) + α k * (c + γ * Q k ((), ())) at h
      have hlin : (1 - α k) * Q k ((), ()) + α k * (c + γ * Q k ((), ())) - c / (1 - γ) =
          (1 - (1 - γ) * α k) * (Q k ((), ()) - c / (1 - γ)) := by
        field_simp
        ring
      rw [h, hlin, ih, Finset.prod_range_succ]
      ring
  have hprod : 0 ≤ ∏ k ∈ Finset.range t, (1 - (1 - γ) * α k) :=
    Finset.prod_nonneg fun k _ => by nlinarith [(hα k).1, (hα k).2]
  rw [optimalQ_oneMDP, dist_unit, dist_unit, herr t, abs_mul, abs_of_nonneg hprod]

/-- With the steps `α_k = 1/(k+1)`, the error after `t ≥ 1` steps is at most
`(t + 1) ^ (-(1 - γ))` times the initial error. -/
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {Q : ℕ → S × A → ℝ}
    (hQ : ∀ k, Q (k + 1) =
      (1 - 1 / ((k : ℝ) + 1)) • Q k + (1 / ((k : ℝ) + 1)) • qBellman M γ (Q k))
    {t : ℕ} (ht : 1 ≤ t) :
    dist (Q t) (optimalQ M γ hM hγ0 hγ1) ≤
      ((t : ℝ) + 1) ^ (-(1 - γ)) * dist (Q 0) (optimalQ M γ hM hγ0 hγ1) := by
  have hα : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 := fun k =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]⟩
  exact (dist_optimalQ_le (α := fun k => 1 / ((k : ℝ) + 1)) hM hγ0 hγ1 hα hQ t).trans
    (mul_le_mul_of_nonneg_right (prod_stepSize_bounds hγ0 hγ1.le ht).2.1 dist_nonneg)

/-- With the rescaled steps `α_k = 1/(1 + (1 - γ)(k + 1))`, the error after `t ≥ 1` steps is at
most `1/(1 + (1 - γ) t)` times the initial error. -/
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {Q : ℕ → S × A → ℝ}
    (hQ : ∀ k, Q (k + 1) = (1 - 1 / (1 + (1 - γ) * ((k : ℝ) + 1))) • Q k +
      (1 / (1 + (1 - γ) * ((k : ℝ) + 1))) • qBellman M γ (Q k))
    {t : ℕ} (ht : 1 ≤ t) :
    dist (Q t) (optimalQ M γ hM hγ0 hγ1) ≤
      1 / (1 + (1 - γ) * t) * dist (Q 0) (optimalQ M γ hM hγ0 hγ1) := by
  have hβ : 0 ≤ 1 - γ := by linarith
  have hα : ∀ k : ℕ, 1 / (1 + (1 - γ) * ((k : ℝ) + 1)) ∈ Set.Icc (0 : ℝ) 1 := fun k =>
    ⟨by positivity, by
      rw [div_le_one (by positivity)]
      nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]⟩
  have h := dist_optimalQ_le (α := fun k => 1 / (1 + (1 - γ) * ((k : ℝ) + 1))) hM hγ0 hγ1 hα
    hQ t
  rwa [(prod_stepSize_bounds hγ0 hγ1.le ht).2.2] at h

end CSLibExtTest.Algorithms.Lean.MDP.ExpectedQLearning
