/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.ActionGapOperators

/-!
# Sandwiched Bellman updates: examples

* Bellman iteration satisfies the hypotheses with `α = 0`, so the state maxima of its iterates
  converge to the optimal values.
* One state, two actions with rewards `1` and `0`, discount `0` and `α = 1/2`: the constant
  sequence at the action values `(1, -1)` satisfies the hypotheses, the optimal value is `1` and
  the optimal action values are `(1, 0)`. The gap of the second action is `2`, which is the upper
  bound `g / (1 - α)` of the theorem with `g = 1`, and the second action is eventually not a
  maximizing action.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ActionGapOperators

open Filter Topology Cslib.Algorithms.Lean.MarkovDecision

/-- Bellman iteration is the case `α = 0`. -/
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (Q₀ : S × A → ℝ) (s : S) :
    Tendsto (fun k => qMax ((qBellman M γ)^[k] Q₀) s) atTop
      (𝓝 (optimalValue M γ hM hγ0 hγ1 s)) :=
  (sandwiched_qBellman_spec hM hγ0 hγ1 (α := 0) zero_lt_one
    (Q := fun k => (qBellman M γ)^[k] Q₀)
    (fun k p => by simp [Function.iterate_succ_apply'])
    (fun k p => by simp [Function.iterate_succ_apply'])).1 s

/-- One state, two actions: reward `1` for `true` and `0` for `false`; the only transition
stays in the state. -/
noncomputable def M₁ : MDP Unit Bool ℝ where
  reward _ b := if b then 1 else 0
  prob _ _ _ := 1

theorem M₁_stochastic : M₁.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [M₁]⟩

/-- The action values `(1, -1)` on `(true, false)`. -/
noncomputable def Q₁ : Unit × Bool → ℝ := fun p => if p.2 then 1 else -1

theorem qMax_Q₁ (s : Unit) : qMax Q₁ s = 1 :=
  le_antisymm (Finset.sup'_le _ _ fun b _ => by cases b <;> norm_num [Q₁])
    (Finset.le_sup'_of_le _ (Finset.mem_univ true) (by norm_num [Q₁]))

theorem qBellman_Q₁ (p : Unit × Bool) : qBellman M₁ 0 Q₁ p = if p.2 then 1 else 0 := by
  simp [qBellman, qValue, M₁]

/-- The constant sequence at `Q₁` satisfies both inequalities with `α = 1/2`. -/
theorem hlow₁ : ∀ (k : ℕ) (p : Unit × Bool), qBellman M₁ 0 ((fun _ => Q₁) k) p -
    1 / 2 * (qMax ((fun _ => Q₁) k) p.1 - (fun _ => Q₁) k p) ≤ (fun _ => Q₁) (k + 1) p := by
  rintro k ⟨s, b⟩
  simp only [qBellman_Q₁, qMax_Q₁]
  cases b <;> norm_num [Q₁]

theorem hup₁ : ∀ (k : ℕ) (p : Unit × Bool),
    (fun _ => Q₁) (k + 1) p ≤ qBellman M₁ 0 ((fun _ => Q₁) k) p := by
  rintro k ⟨s, b⟩
  simp only [qBellman_Q₁]
  cases b <;> norm_num [Q₁]

theorem optimalValue_M₁ :
    optimalValue M₁ 0 M₁_stochastic le_rfl zero_lt_one = fun _ => 1 := by
  refine (eq_optimalValue_of_bellman_eq M₁_stochastic le_rfl zero_lt_one ?_).symm
  funext s
  exact le_antisymm (Finset.sup'_le _ _ fun b _ => by cases b <;> norm_num [qValue, M₁])
    (Finset.le_sup'_of_le _ (Finset.mem_univ true) (by norm_num [qValue, M₁]))

theorem optimalQ_M₁_false :
    optimalQ M₁ 0 M₁_stochastic le_rfl zero_lt_one ((), false) = 0 := by
  rw [optimalQ_eq_qValue]
  simp [qValue, M₁]

/-- The gap of the second action is `2 = g / (1 - α)` at every step: the upper bound of the
theorem is attained. -/
example (k : ℕ) : qMax ((fun _ => Q₁) k) () - (fun _ => Q₁) k ((), false) =
    (optimalValue M₁ 0 M₁_stochastic le_rfl zero_lt_one () -
      optimalQ M₁ 0 M₁_stochastic le_rfl zero_lt_one ((), false)) / (1 - 1 / 2) := by
  rw [optimalValue_M₁, optimalQ_M₁_false, qMax_Q₁]
  norm_num [Q₁]

/-- The theorem's upper bound for this sequence: eventually the gap of the second action is at
most `2 + ε`. -/
example (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k : ℕ in atTop,
    qMax ((fun _ => Q₁) k) () - (fun _ => Q₁) k ((), false) ≤ 2 + ε := by
  have h := ((sandwiched_qBellman_spec M₁_stochastic le_rfl zero_lt_one
    (by norm_num : (1 / 2 : ℝ) < 1) hlow₁ hup₁).2 ((), false) ε hε)
  rw [optimalValue_M₁, optimalQ_M₁_false] at h
  refine h.mono fun k hk => ?_
  norm_num at hk
  linarith [hk.2]

/-- The second action, which is not optimal, is eventually not a maximizing action. -/
example : ∀ᶠ k : ℕ in atTop, (fun _ => Q₁) k ((), false) < qMax ((fun _ => Q₁) k) () :=
  (sandwiched_qBellman_gap M₁_stochastic le_rfl zero_lt_one (by norm_num : (1 / 2 : ℝ) < 1)
    hlow₁ hup₁ ((), false)).2 (by rw [optimalValue_M₁, optimalQ_M₁_false]; norm_num)

end CSLibExtTest.Algorithms.Lean.MDP.ActionGapOperators
