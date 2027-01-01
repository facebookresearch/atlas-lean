/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.OptimalPolicySets
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Tests for which sets of policies a reward can make optimal

The tests take the process as a hypothesis, with any stochastic transitions and any discount
$0 \le \gamma < 1$.

* Two states and two actions: $9$ sets of policies can be asked for.
* Three states and two actions: $27$ sets.
* The reward of the box with $A_0 = \{0\}$ and $A_1$ all actions: the policies optimal at every
  state are those with $\pi(0) = 0$.
* Two states and two actions: the constant policies cannot be asked for.
* One state: every nonempty set of policies can be asked for.
* Two states, two actions, transitions independent of the action:
  $V^{00} + V^{11} = V^{01} + V^{10}$.
-/

open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.OptimalPolicySets

namespace CSLibExtTest.Algorithms.Lean.MDP.OptimalPolicySets

/-- For two states and two actions, any stochastic transitions and any discount $0 \le \gamma < 1$,
exactly $9$ sets of deterministic stationary policies are the set of policies optimal at every state
for some reward. -/
example (M : MDP (Fin 2) (Fin 2) ℝ) {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    {P : Set (Fin 2 → Fin 2) | ∃ r : Fin 2 → Fin 2 → ℝ,
      optimalPolicies (withReward M r) γ hM hγ0 hγ1 = P}.ncard = 9 := by
  rw [count_expressible M hM hγ0 hγ1]
  simp

/-- For three states and two actions, any stochastic transitions and any discount
$0 \le \gamma < 1$, exactly $27$ sets of deterministic stationary policies are the set of policies
optimal at every state for some reward. -/
example (M : MDP (Fin 3) (Fin 2) ℝ) {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    {P : Set (Fin 3 → Fin 2) | ∃ r : Fin 3 → Fin 2 → ℝ,
      optimalPolicies (withReward M r) γ hM hγ0 hγ1 = P}.ncard = 27 := by
  rw [count_expressible M hM hγ0 hγ1]
  simp

/-- For two states and two actions, the reward $0$ on the actions of $A_0 = \{0\}$ and
$A_1 = \{0, 1\}$ and $-1$ elsewhere makes the deterministic stationary policies optimal at every
state exactly those with $\pi(0) = 0$. -/
example (M : MDP (Fin 2) (Fin 2) ℝ) {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optimalPolicies (withReward M fun s a => if a ∈ ![{0}, Finset.univ] s then 0 else -1)
      γ hM hγ0 hγ1 = {π | π 0 = 0} := by
  rw [every_box M hM hγ0 hγ1 ![{0}, Finset.univ] fun s => by fin_cases s <;> simp]
  ext π
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
  constructor
  · intro h
    simpa using h 0
  · intro h s
    fin_cases s <;> simp [h]

/-- For two states and two actions, no reward makes the constant policies exactly the deterministic
stationary policies optimal at every state. -/
example (M : MDP (Fin 2) (Fin 2) ℝ) {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (r : Fin 2 → Fin 2 → ℝ) :
    optimalPolicies (withReward M r) γ hM hγ0 hγ1 ≠ {π | ∃ c, ∀ s, π s = c} :=
  constant_policies M hM hγ0 hγ1 (s₁ := 0) (s₂ := 1) (by decide) (a := 0) (b := 1) (by decide) r

/-- With one state, every nonempty set of deterministic stationary policies is the set of policies
optimal at every state for some reward. -/
example {A : Type*} [Fintype A] [Nonempty A] (M : MDP Unit A ℝ) {γ : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (P : Set (Unit → A)) (hP : P.Nonempty) :
    ∃ r : Unit → A → ℝ, optimalPolicies (withReward M r) γ hM hγ0 hγ1 = P := by
  refine (expressible_iff M hM hγ0 hγ1 P).2 ⟨hP, fun π hπ π' hπ' π'' h => ?_⟩
  rcases h () with h | h
  · have : π'' = π := funext fun u => by cases u; exact h
    rwa [this]
  · have : π'' = π' := funext fun u => by cases u; exact h
    rwa [this]

/-- For two states and two actions, with transitions that do not depend on the action,
$V^{00} + V^{11} = V^{01} + V^{10}$, where $V^{ab}$ is the value of the policy that plays $a$ in
state $0$ and $b$ in state $1$. -/
example (M : MDP (Fin 2) (Fin 2) ℝ) {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hP : ∀ s a a', M.prob s a = M.prob s a') :
    policyValue M γ hM hγ0 hγ1 (fun _ => 0) + policyValue M γ hM hγ0 hγ1 (fun _ => 1) =
      policyValue M γ hM hγ0 hγ1 ![0, 1] + policyValue M γ hM hγ0 hγ1 ![1, 0] := by
  have h := (action_free_transitions M hM hγ0 hγ1 hP (fun _ => 0) (fun _ => 1)
    ({0} : Set (Fin 2))).1
  have e1 : (fun s : Fin 2 => if s ∈ ({0} : Set (Fin 2)) then (0 : Fin 2) else 1) = ![0, 1] := by
    funext s
    fin_cases s <;> simp
  have e2 : (fun s : Fin 2 => if s ∈ ({0} : Set (Fin 2)) then (1 : Fin 2) else 0) = ![1, 0] := by
    funext s
    fin_cases s <;> simp
  rw [e1, e2] at h
  exact h

end CSLibExtTest.Algorithms.Lean.MDP.OptimalPolicySets
