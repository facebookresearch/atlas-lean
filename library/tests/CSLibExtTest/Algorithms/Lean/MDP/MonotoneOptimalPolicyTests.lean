/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.MonotoneOptimalPolicy
import Mathlib.Data.Fintype.BigOperators

/-!
# Tests for monotone optimal policies

States and actions are `Bool` (`false < true`): state `false` is low, state `true` is high;
action `false` waits and action `true` acts; `γ = 1/2`. Each process is given by its rewards and
by the probability `p s a` of moving to the high state.

* `Mup`: rewards `0, -1` in the low state and `1, 1` in the high state, and `p` equal to
  `0, 1/2` in the low state and `1/2, 1` in the high state. The four conditions hold, the optimal
  value is `(0, 2)`, and the optimal policy waits in the low state and acts in the high state: it
  switches once and is nondecreasing, as the theorem says.
* `Mdown`: rewards `0` in the low state and `1` in the high state, and `p` equal to `0, 1/2` in the
  low state and `1, 1/2` in the high state. The rewards and the tails are nondecreasing in the
  state and the rewards have increasing differences, but the tails do not. The optimal value is
  `(2/3, 2)`, and the only greedy policy acts in the low state and waits in the high state: it is
  decreasing.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.MonotoneOptimalPolicy

/-- A process on `Bool × Bool` with rewards `r` and probability `p s a` of moving to `true`. -/
noncomputable def mdp (r p : Bool → Bool → ℝ) : MDP Bool Bool ℝ :=
  ⟨r, fun s a y => if y then p s a else 1 - p s a⟩

theorem mdp_stochastic {r p : Bool → Bool → ℝ} (hp : ∀ s a, 0 ≤ p s a ∧ p s a ≤ 1) :
    (mdp r p).Stochastic :=
  ⟨fun s a y => by
    cases y
    · simp only [mdp, Bool.false_eq_true, ↓reduceIte]
      linarith [(hp s a).2]
    · exact (hp s a).1, fun s a => by simp [mdp]⟩

/-- A real function on `Bool` is nondecreasing as soon as its value at `false` is at most its
value at `true`. -/
theorem monotone_bool {f : Bool → ℝ} (h : f false ≤ f true) : Monotone f := by
  intro s s' hs
  cases s <;> cases s'
  · exact le_rfl
  · exact h
  · exact absurd hs (by decide)
  · exact le_rfl

/-- On `Bool × Bool`, increasing differences reduce to one inequality. -/
theorem incdiff_bool {f : Bool → Bool → ℝ}
    (h : f true false - f false false ≤ f true true - f false true) :
    ∀ s s' a a', s ≤ s' → a ≤ a' → f s' a - f s a ≤ f s' a' - f s a' := by
  intro s s' a a' hs ha
  cases s <;> cases s' <;> cases a <;> cases a' <;>
    first | exact absurd hs (by decide) | exact absurd ha (by decide) | linarith

/-- The tail probabilities: `1` for `k = false` and `p s a` for `k = true`. -/
theorem tail_mdp (r p : Bool → Bool → ℝ) (k s a : Bool) :
    ∑ y ∈ univ.filter (fun y => k ≤ y), (mdp r p).prob s a y = if k then p s a else 1 := by
  cases k <;> simp [mdp, Finset.sum_filter]

/-! ### The four conditions hold: a nondecreasing optimal policy -/

/-- Rewards of `Mup`. -/
noncomputable def rUp (s a : Bool) : ℝ := if s then 1 else if a then -1 else 0

/-- Probability of moving to the high state in `Mup`. -/
noncomputable def pUp (s a : Bool) : ℝ := if s then (if a then 1 else 1 / 2) else
  (if a then 1 / 2 else 0)

theorem pUp_mem (s a : Bool) : 0 ≤ pUp s a ∧ pUp s a ≤ 1 := by
  cases s <;> cases a <;> norm_num [pUp]

theorem optimalValue_up : optimalValue (mdp rUp pUp) (1 / 2) (mdp_stochastic pUp_mem)
    (by norm_num) (by norm_num) = fun s => if s then 2 else 0 := by
  refine (eq_optimalValue_of_bellman_eq (mdp_stochastic pUp_mem) (by norm_num) (by norm_num)
    ?_).symm
  funext s
  apply le_antisymm
  · exact sup'_le _ _ fun b _ => by
      cases s <;> cases b <;> norm_num [qValue, mdp, rUp, pUp, Fintype.sum_bool]
  · refine le_trans (le_of_eq ?_) (le_sup' _ (mem_univ s))
    cases s <;> norm_num [qValue, mdp, rUp, pUp, Fintype.sum_bool]

/-- In `Mup` the four conditions hold, and the policy that waits in the low state and acts in the
high state is the largest greedy policy for the optimal value: it is nondecreasing and optimal. -/
example :
    Monotone (fun s : Bool => s) ∧
      policyValue (mdp rUp pUp) (1 / 2) (mdp_stochastic pUp_mem) (by norm_num) (by norm_num)
          (fun s => s) = fun s => if s then 2 else 0 := by
  have hq : ∀ k s a, (fun k s a => if k then pUp s a else 1) k s a =
      ∑ y ∈ univ.filter (fun y => k ≤ y), (mdp rUp pUp).prob s a y :=
    fun k s a => (tail_mdp rUp pUp k s a).symm
  have h := monotone_optimal_policy (γ := 1 / 2) (mdp_stochastic pUp_mem) (by norm_num)
    (by norm_num) hq
    (fun a => monotone_bool (by cases a <;> norm_num [mdp, rUp]))
    (fun k a => monotone_bool (by cases k <;> cases a <;> norm_num [pUp]))
    (incdiff_bool (by norm_num [mdp, rUp]))
    (fun k => incdiff_bool (by cases k <;> norm_num [pUp]))
  have hQ : ∀ s b, qValue (mdp rUp pUp) (1 / 2) (optimalValue (mdp rUp pUp) (1 / 2)
      (mdp_stochastic pUp_mem) (by norm_num) (by norm_num)) s b ≤
        qValue (mdp rUp pUp) (1 / 2) (optimalValue (mdp rUp pUp) (1 / 2)
          (mdp_stochastic pUp_mem) (by norm_num) (by norm_num)) s s := by
    intro s b
    rw [optimalValue_up]
    cases s <;> cases b <;> norm_num [qValue, mdp, rUp, pUp, Fintype.sum_bool]
  have hlarge : ∀ s b, (∀ b', qValue (mdp rUp pUp) (1 / 2) (optimalValue (mdp rUp pUp) (1 / 2)
      (mdp_stochastic pUp_mem) (by norm_num) (by norm_num)) s b' ≤
        qValue (mdp rUp pUp) (1 / 2) (optimalValue (mdp rUp pUp) (1 / 2)
          (mdp_stochastic pUp_mem) (by norm_num) (by norm_num)) s b) → b ≤ s := by
    intro s b hb
    have := hb s
    rw [optimalValue_up] at this
    cases s <;> cases b <;>
      first | exact le_rfl | exact Bool.false_le _ |
        norm_num [qValue, mdp, rUp, pUp, Fintype.sum_bool] at this
  obtain ⟨hmono, hopt⟩ := h.2.2.1 (fun s => s) hQ (Or.inl hlarge)
  exact ⟨hmono, hopt.trans optimalValue_up⟩

/-! ### Without increasing differences of the tails: a decreasing optimal policy -/

/-- Rewards of `Mdown`. -/
noncomputable def rDown (s _ : Bool) : ℝ := if s then 1 else 0

/-- Probability of moving to the high state in `Mdown`. -/
noncomputable def pDown (s a : Bool) : ℝ := if s then (if a then 1 / 2 else 1) else
  (if a then 1 / 2 else 0)

theorem pDown_mem (s a : Bool) : 0 ≤ pDown s a ∧ pDown s a ≤ 1 := by
  cases s <;> cases a <;> norm_num [pDown]

theorem optimalValue_down : optimalValue (mdp rDown pDown) (1 / 2) (mdp_stochastic pDown_mem)
    (by norm_num) (by norm_num) = fun s => if s then 2 else 2 / 3 := by
  refine (eq_optimalValue_of_bellman_eq (mdp_stochastic pDown_mem) (by norm_num) (by norm_num)
    ?_).symm
  funext s
  apply le_antisymm
  · exact sup'_le _ _ fun b _ => by
      cases s <;> cases b <;> norm_num [qValue, mdp, rDown, pDown, Fintype.sum_bool]
  · refine le_trans (le_of_eq ?_) (le_sup' _ (mem_univ (!s)))
    cases s <;> norm_num [qValue, mdp, rDown, pDown, Fintype.sum_bool]

/-- In `Mdown` the rewards and the tails are nondecreasing in the state and the rewards have
increasing differences, the tails do not, and every greedy policy for the optimal value acts in
the low state and waits in the high state, so none is nondecreasing. -/
example :
    (∀ a, Monotone fun s => (mdp rDown pDown).reward s a) ∧
    (∀ k a, Monotone fun s => ∑ y ∈ univ.filter (fun y => k ≤ y), (mdp rDown pDown).prob s a y) ∧
    (∀ s s' a a', s ≤ s' → a ≤ a' → (mdp rDown pDown).reward s' a - (mdp rDown pDown).reward s a ≤
      (mdp rDown pDown).reward s' a' - (mdp rDown pDown).reward s a') ∧
    pDown true false - pDown false false > pDown true true - pDown false true ∧
    ∀ σ : Bool → Bool, (∀ s b, qValue (mdp rDown pDown) (1 / 2) (optimalValue (mdp rDown pDown)
        (1 / 2) (mdp_stochastic pDown_mem) (by norm_num) (by norm_num)) s b ≤
      qValue (mdp rDown pDown) (1 / 2) (optimalValue (mdp rDown pDown) (1 / 2)
        (mdp_stochastic pDown_mem) (by norm_num) (by norm_num)) s (σ s)) →
      σ false = true ∧ σ true = false ∧ ¬ Monotone σ := by
  refine ⟨fun a s s' hs => ?_, fun k a s s' hs => ?_, fun s s' a a' hs ha => ?_,
    by norm_num [pDown], fun σ hσ => ?_⟩
  · exact monotone_bool (f := fun s => (mdp rDown pDown).reward s a)
      (by norm_num [mdp, rDown]) hs
  · simp only [tail_mdp]
    exact monotone_bool (f := fun s => if k then pDown s a else 1)
      (by cases k <;> cases a <;> norm_num [pDown]) hs
  · exact incdiff_bool (f := (mdp rDown pDown).reward) (by norm_num [mdp, rDown]) s s' a a' hs ha
  · have h0 := hσ false (!σ false)
    have h1 := hσ true (!σ true)
    rw [optimalValue_down] at h0 h1
    have hf : σ false = true := by
      by_contra h
      rw [Bool.not_eq_true] at h
      rw [h] at h0
      norm_num [qValue, mdp, rDown, pDown, Fintype.sum_bool] at h0
    have ht : σ true = false := by
      by_contra h
      rw [Bool.not_eq_false] at h
      rw [h] at h1
      norm_num [qValue, mdp, rDown, pDown, Fintype.sum_bool] at h1
    refine ⟨hf, ht, fun hm => ?_⟩
    have := hm (Bool.false_le true)
    rw [hf, ht] at this
    exact absurd this (by decide)

end CSLibExtTest.Algorithms.Lean.MDP.MonotoneOptimalPolicy
