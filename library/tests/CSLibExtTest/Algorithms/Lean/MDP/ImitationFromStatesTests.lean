/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ImitationFromStates

/-!
# Tests: imitating a teacher whose actions are not seen

* `moves_revealed`: two states and two actions, the action chooses the next state; the states
  reveal every policy.
* `one_action_revealed`: with one action the states reveal the policy.
* `three_actions_two_states`: two states and three actions, the third a fair coin between the two
  states; two explicit different policies have the same matrix of state transitions.
* `three_actions_dependent`: the same example from the bound on the number of actions.
* `fit_by_third_action`: there the third action alone is a best fit, in relative entropy, of the
  teacher's next-state law.
* `ten_and_zero`: for $\gamma = 9/10$ the example with one state gives the values $10$ and $0$.
* `discount_zero`: for $\gamma = 0$ two policies with different matrices of state transitions have
  the same values for every reward that is a function of the state.
-/

open Finset MeasureTheory InformationTheory Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.ImitationFromStates

namespace CSLibExtTest.Algorithms.Lean.MDP.ImitationFromStates

-- Two states and two actions: the action `a` moves to the state `a`.
noncomputable def moves : MDP Bool Bool ℝ := ⟨fun _ _ => 0, fun _ a t => if t = a then 1 else 0⟩

-- The process `moves` is stochastic.
theorem moves_stochastic : moves.Stochastic :=
  ⟨fun _ a t => by simp only [moves]; split_ifs <;> norm_num,
    fun _ a => by cases a <;> simp [moves]⟩

/-- **When the action chooses the next state, the states reveal every policy.** In the process
with two states and two actions in which the action $a$ leads to the state $a$, two stationary
stochastic policies with the same matrix of state transitions are equal. -/
theorem moves_revealed {π π' : Bool → Bool → ℝ} (hπ : IsRowStochastic π)
    (hπ' : IsRowStochastic π') (h : stateKernel moves π = stateKernel moves π') : π = π' := by
  refine (transitions_reveal_policy_iff moves).1.2 (fun s => ?_) π π' hπ hπ' h
  rw [affineIndependent_iff]
  intro u w _ hw e he
  have := congrFun hw e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, moves, mul_ite, mul_one, mul_zero,
    Pi.zero_apply] at this
  rw [sum_ite_eq] at this
  simpa [he] using this

/-- **With one action, the states reveal the policy.** In a decision process with finitely many
states and one action, two stationary stochastic policies with the same matrix of state
transitions are equal. -/
theorem one_action_revealed {S : Type*} [Fintype S] (M : MDP S Unit ℝ)
    {π π' : S → Unit → ℝ} (hπ : IsRowStochastic π) (hπ' : IsRowStochastic π')
    (h : stateKernel M π = stateKernel M π') : π = π' :=
  (transitions_reveal_policy_iff M).1.2 (fun _ => affineIndependent_of_subsingleton ℝ _)
    π π' hπ hπ' h

-- Two states and three actions: the first leads to `true`, the second to `false`, the third to
-- each with probability `1/2`.
noncomputable def coin : MDP Bool (Fin 3) ℝ where
  reward _ _ := 0
  prob _ a t := if a = 0 then (if t then 1 else 0) else if a = 1 then (if t then 0 else 1)
    else 1 / 2

-- The process `coin` is stochastic.
theorem coin_stochastic : coin.Stochastic := by
  refine ⟨fun _ a t => ?_, fun _ a => ?_⟩
  · simp only [coin]
    split_ifs <;> norm_num
  · fin_cases a <;> simp [coin]

-- The teacher: the first two actions with probability `1/2` each.
noncomputable def half : Bool → Fin 3 → ℝ := fun _ a => if a = 2 then 0 else 1 / 2

-- The student: always the third action.
noncomputable def third : Bool → Fin 3 → ℝ := fun _ a => if a = 2 then 1 else 0

-- Both are stationary stochastic policies.
theorem half_rowStochastic : IsRowStochastic half :=
  ⟨fun _ a => by simp only [half]; split_ifs <;> norm_num,
    fun _ => by simp [half, Fin.sum_univ_three]; norm_num⟩

-- Both are stationary stochastic policies.
theorem third_rowStochastic : IsRowStochastic third :=
  ⟨fun _ a => by simp only [third]; split_ifs <;> norm_num,
    fun _ => by simp [third]⟩

/-- **Three actions and two states: the states do not reveal the policy.** In the process with two
states and three actions in which the first action leads to the first state, the second to the
second state and the third to each with probability $1/2$, the policy that takes the first two
actions with probability $1/2$ each and the policy that always takes the third action are
different and have the same matrix of state transitions, $1/2$ everywhere. -/
theorem three_actions_two_states :
    half ≠ third ∧ stateKernel coin half = stateKernel coin third ∧
      ∀ s t, stateKernel coin half s t = 1 / 2 := by
  have hk : ∀ s t, stateKernel coin half s t = 1 / 2 := by
    intro s t
    cases t <;> simp [stateKernel, coin, half, Fin.sum_univ_three]
  have hk' : ∀ s t, stateKernel coin third s t = 1 / 2 := by
    intro s t
    simp [stateKernel, coin, third, Fin.sum_univ_three]
  refine ⟨fun h => ?_, funext fun s => funext fun t => by rw [hk, hk'], hk⟩
  have := congrFun (congrFun h true) 2
  simp [half, third] at this

/-- **The same example from the bound on the number of actions.** In the process with two states
and three actions of the previous test, the next-state laws of the three actions are not affinely
independent at the first state. -/
theorem three_actions_dependent : ¬ AffineIndependent ℝ (coin.prob true) :=
  (more_actions_than_states coin_stochastic (by simp) true).1

/-- **The third action alone is a best fit of the teacher's next-state law.** In the process with
two states and three actions of the previous tests, with the teacher that takes the first two
actions with probability $1/2$ each, the law that puts all its mass on the third action minimises,
among the laws on the actions, the relative entropy of the teacher's next-state law at the first
state with respect to the student's. -/
theorem fit_by_third_action (ν' : Fin 3 → ℝ) (h0 : ∀ a, 0 ≤ ν' a) (h1 : ∑ a, ν' a = 1) :
    klDiv (nextStateLaw coin true (half true)) (nextStateLaw coin true (third true)) ≤
      klDiv (nextStateLaw coin true (half true)) (nextStateLaw coin true ν') := by
  refine (relative_entropy_fit true (fun a t => coin_stochastic.1 true a t) half_rowStochastic
    (fun a => third_rowStochastic.1 true a)).1.2 (fun t => ?_) ν' h0 h1
  have := congrFun (congrFun three_actions_two_states.2.1 true) t
  simpa only [stateKernel] using this.symm

/-- **For $\gamma = 9/10$, two policies with the same matrix of state transitions can have the
values $10$ and $0$.** In the process with one state and two actions that both stay in it, with
the rewards $1$ and $0$, the policies that always take the first and always take the second action
have the same matrix of state transitions and the values $10$ and $0$ for the discount $9/10$. -/
theorem ten_and_zero :
    ∃ (M : MDP Unit Bool ℝ) (hM : M.Stochastic) (π π' : Unit → Bool → ℝ)
      (hπ : IsRowStochastic π) (hπ' : IsRowStochastic π'),
      stateKernel M π = stateKernel M π' ∧
      stochPolicyValue M (9 / 10) hM (by norm_num) (by norm_num) π hπ () = 10 ∧
      stochPolicyValue M (9 / 10) hM (by norm_num) (by norm_num) π' hπ' () = 0 := by
  obtain ⟨M, hM, π, π', hπ, hπ', hk, -, h1, h2⟩ :=
    same_states_different_values (γ := 9 / 10) (by norm_num) (by norm_num)
  refine ⟨M, hM, π, π', hπ, hπ', hk, ?_, h2⟩
  rw [h1]
  norm_num

-- The policy that always takes the action `b`.
noncomputable def always (b : Bool) : Bool → Bool → ℝ := fun _ a => if a = b then 1 else 0

-- It is a stationary stochastic policy.
theorem always_rowStochastic (b : Bool) : IsRowStochastic (always b) :=
  ⟨fun _ a => by simp only [always]; split_ifs <;> norm_num,
    fun _ => by cases b <;> simp [always]⟩

/-- **For $\gamma = 0$ the values do not see the transitions.** In the process with two states and
two actions in which the action $a$ leads to the state $a$, the policies that always take one
action and always take the other have different matrices of state transitions, and for the
discount $0$ they have the same value $f$ for every reward $f$ that is a function of the state. -/
theorem discount_zero :
    stateKernel moves (always true) ≠ stateKernel moves (always false) ∧
    ∀ f : Bool → ℝ,
      stochPolicyValue (withStateReward moves f) 0 moves_stochastic le_rfl one_pos
          (always true) (always_rowStochastic true) =
        stochPolicyValue (withStateReward moves f) 0 moves_stochastic le_rfl one_pos
          (always false) (always_rowStochastic false) := by
  have hv : ∀ (b : Bool) (f : Bool → ℝ),
      stochPolicyValue (withStateReward moves f) 0 moves_stochastic le_rfl one_pos
        (always b) (always_rowStochastic b) = f := by
    intro b f
    symm
    refine eq_chainValue (isRowStochastic_stateKernel moves_stochastic (always_rowStochastic b))
      le_rfl one_pos fun s => ?_
    cases b <;> simp [policyReward, withStateReward, always]
  refine ⟨fun h => ?_, fun f => by rw [hv, hv]⟩
  have := congrFun (congrFun h true) true
  simp [stateKernel, moves, always] at this

end CSLibExtTest.Algorithms.Lean.MDP.ImitationFromStates
