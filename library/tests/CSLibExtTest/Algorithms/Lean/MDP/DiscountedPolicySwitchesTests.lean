/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.DiscountedPolicySwitches
import Mathlib.Tactic.NormNum

/-!
# Tests for the switching rules of discounted policy iteration

* One state with two admissible actions, rewards $0$ and $1$, and discount $1/2$: from the policy
  of reward $0$, of value $0$, the gain is $1$; every step of Howard's policy iteration and every
  step of Simplex-PI takes the action of reward $1$, of value $2$, and from it no state has a
  positive gain.
* In the same process, where every action is admissible, the value $2$ of the action of reward $1$
  is the optimal value.
* In the same process with only the action of reward $0$ admissible, the model that copies it into
  the action of reward $1$ has the optimal value $0$, the value of the only admissible policy, below
  the optimal value $2$ of the process; its two pairs form one class of copies.

The first example assumes a step of Howard's policy iteration or of Simplex-PI from the policy of
reward $0$; every other hypothesis is proved.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision

-- One state, two actions; the action `true` pays `1`.
private def coinMDP : MDP Unit Bool ℝ := ⟨fun _ a => if a then 1 else 0, fun _ _ _ => 1⟩

private lemma coinMDP_stochastic : coinMDP.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [coinMDP]⟩

-- Both actions are admissible.
private def bothActions : Cslib.Algorithms.Lean.MarkovDecision.UCT.Menu Unit Bool :=
  ⟨fun _ => univ, fun _ => univ_nonempty⟩

private lemma value_const (b : Bool) (v : ℝ) (hv : (if b then (1 : ℝ) else 0) + 1 / 2 * v = v) :
    policyValue coinMDP (1 / 2) coinMDP_stochastic (by norm_num) (by norm_num) (fun _ => b) =
      fun _ => v := by
  refine (eq_policyValue_of_policyBellman_eq coinMDP_stochastic _ _ _ ?_).symm
  funext s
  simp only [policyBellman, qValue, coinMDP, Finset.univ_unique, Finset.sum_singleton, one_mul]
  exact hv

private lemma gain_false :
    switchGain coinMDP (1 / 2) coinMDP_stochastic (by norm_num) (by norm_num) bothActions
      (fun _ => false) () = 1 := by
  rw [switchGain, value_const false 0 (by norm_num)]
  simp [qValue, coinMDP, bothActions, sup'_insert]

example (π' : Unit → Bool) (h :
    IsHowardSwitch coinMDP (1 / 2) coinMDP_stochastic (by norm_num) (by norm_num) bothActions
      (fun _ => false) π' ∨
    IsSimplexSwitch coinMDP (1 / 2) coinMDP_stochastic (by norm_num) (by norm_num) bothActions
      (fun _ => false) π') :
    π' = (fun _ => true) ∧
      policyValue coinMDP (1 / 2) coinMDP_stochastic (by norm_num) (by norm_num) π' =
        (fun _ => 2) ∧
      ∀ s, switchGain coinMDP (1 / 2) coinMDP_stochastic (by norm_num) (by norm_num) bothActions
        π' s ≤ 0 := by
  have hq : ∀ s, qValue coinMDP (1 / 2) (policyValue coinMDP (1 / 2) coinMDP_stochastic
      (by norm_num) (by norm_num) (fun _ => false)) s (π' s) =
      (bothActions.actions s).sup' (bothActions.nonempty s) (qValue coinMDP (1 / 2)
        (policyValue coinMDP (1 / 2) coinMDP_stochastic (by norm_num) (by norm_num)
          (fun _ => false)) s) := by
    intro s
    rcases h with h | ⟨s₀, -, -, -, hq, -⟩
    · exact ((h s).1 (by rw [gain_false]; norm_num)).2
    · exact hq
  have hπ' : π' = fun _ => true := by
    funext s
    have := hq s
    rw [value_const false 0 (by norm_num)] at this
    revert this
    cases π' s <;> simp [qValue, coinMDP, bothActions, sup'_insert]
  subst hπ'
  refine ⟨rfl, value_const true 2 (by norm_num), fun s => ?_⟩
  rw [switchGain, value_const true 2 (by norm_num)]
  simp [qValue, coinMDP, bothActions, sup'_insert]
  norm_num

example :
    optimalValue coinMDP (1 / 2) coinMDP_stochastic (by norm_num) (by norm_num) = fun _ => 2 := by
  have hgain : ∀ s, switchGain coinMDP (1 / 2) coinMDP_stochastic (by norm_num) (by norm_num)
      bothActions (fun _ => true) s ≤ 0 := by
    intro s
    rw [switchGain, value_const true 2 (by norm_num)]
    simp [qValue, coinMDP, bothActions, sup'_insert]
    norm_num
  rw [← (policyValue_eq_optimalValue_and_isHowardSwitch_greedy coinMDP_stochastic (by norm_num)
    (by norm_num) bothActions (fun _ => rfl) (fun _ => true)).1 hgain]
  exact value_const true 2 (by norm_num)

-- Only the action `false`, of reward `0`, is admissible.
private def onlyFalse : Cslib.Algorithms.Lean.MarkovDecision.UCT.Menu Unit Bool :=
  ⟨fun _ => {false}, fun _ => singleton_nonempty _⟩

example : optimalValue (withCopies coinMDP onlyFalse fun _ => false) (1 / 2)
    (withCopies_stochastic coinMDP_stochastic onlyFalse fun _ => false) (by norm_num)
    (by norm_num) = fun _ => 0 := by
  obtain ⟨π, hπ, h⟩ := (withCopies_reduction (γ := 1 / 2) coinMDP_stochastic (by norm_num)
    (by norm_num) onlyFalse bothActions (fun _ => rfl) (a₀ := fun _ => false)
    (fun _ => mem_singleton_self _)).2.2.2.1
  have hπf : π = fun _ => false := funext fun s => mem_singleton.mp (hπ s)
  rw [← h, hπf]
  exact value_const false 0 (by norm_num)

example : ((univ : Finset (Unit × Bool)).image fun x : Unit × Bool =>
    (x.1, if x.2 ∈ onlyFalse.actions x.1 then x.2 else false)).card = 1 := by
  rw [(withCopies_classes coinMDP (1 / 2) onlyFalse (a₀ := fun _ => false)
    (fun _ => mem_singleton_self _)).2]
  simp [onlyFalse]
