/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# State rewards and first-hit paths in Markov decision processes

We specialize `MDP` to countable states, finitely many actions, and extended nonnegative
state rewards. A transition row is either zero (disabled) or the mass function of a `PMF`
(enabled), and every state has an enabled action. Deterministic schedulers observe nonempty
finite state histories. Finite first-hit paths use state sequences; zero-probability
sequences can be included when summing path weights and weighted rewards.

## References

* Benjamin Lucien Kaminski, Joost-Pieter Katoen, Christoph Matheja, and Federico Olmedo,
  “Weakest Precondition Reasoning for Expected Run-Times of Probabilistic Programs,”
  *Programming Languages and Systems* (ESOP 2016), LNCS 9632, Springer, pp. 364–389,
  [§4, the MDP, scheduler and finite-path definitions](https://doi.org/10.1007/978-3-662-49498-1_15).
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

/-- **Markov decision process with state rewards.** An `MDP` on a countable state type `S` and a
finite action type `A`, with a designated initial state and extended nonnegative rewards
independent of the action. Each transition row is zero (a disabled action) or the mass function
of a `PMF S` (an enabled action), and every state has an enabled action. -/
structure StateRewardMDP (S A : Type*) [Countable S] [Finite A] extends MDP S A ℝ≥0∞ where
  /-- The designated initial state. -/
  initialState : S
  /-- The reward at a state does not depend on the action. -/
  reward_independent : ∀ s a b, reward s a = reward s b
  /-- Each transition row is zero or a probability mass function. -/
  prob_zero_or_pmf : ∀ s a, prob s a = 0 ∨ ∃ μ : PMF S, prob s a = ⇑μ
  /-- Every state has at least one enabled action. -/
  exists_enabled : ∀ s, ∃ (a : A) (μ : PMF S), prob s a = ⇑μ

namespace StateRewardMDP

variable {S A : Type*} [Countable S] [Finite A]

/-- **State reward.** The common reward of the actions at `s`, obtained using any enabled
witness. The choice does not affect the value because rewards are action-independent. -/
noncomputable def stateReward (M : StateRewardMDP S A) (s : S) : ℝ≥0∞ :=
  M.reward s (Classical.choose (M.exists_enabled s))

/-- **Deterministic state-history scheduler.** For every nonempty finite state sequence, select
an action whose transition row at the last state is the mass function of a `PMF S`. Choices may
use the whole sequence and are specified even on histories of probability zero. -/
def Scheduler (M : StateRewardMDP S A) : Type _ :=
  (n : ℕ) → (h : Fin (n + 1) → S) → {a : A // ∃ μ : PMF S, M.prob (h (Fin.last n)) a = ⇑μ}

end StateRewardMDP

/-- **Finite first-hit path.** A state sequence that starts at `s`, ends in `T`, and has no
earlier state in `T`. The length counts transitions; the length-zero path is allowed when
`s ∈ T`. No positive-probability condition is imposed on the sequence. -/
structure FirstHitPath {S : Type*} (s : S) (T : Set S) where
  /-- The number of transitions. -/
  length : ℕ
  /-- The sequence of states, including both endpoints. -/
  states : Fin (length + 1) → S
  /-- The initial state of the path. -/
  start_eq : states 0 = s
  /-- The final state lies in the target. -/
  last_mem : states (Fin.last length) ∈ T
  /-- No state before the final one lies in the target. -/
  before_notMem : ∀ i : Fin length, states i.castSucc ∉ T

namespace FirstHitPath

variable {S A : Type*} [Countable S] [Finite A] {s : S} {T : Set S}

/-- **First-hit path weight.** Multiply the successive transition probabilities, using the
scheduler on the prefix through the current state to choose each action. The empty product
for a length-zero path is `1`. -/
noncomputable def weight (p : FirstHitPath s T) (M : StateRewardMDP S A)
    (σ : M.Scheduler) : ℝ≥0∞ :=
  ∏ i : Fin p.length,
    M.prob (p.states i.castSucc)
      (σ i.val (Fin.take (i.val + 1) (Nat.succ_le_succ i.isLt.le) p.states)).val
      (p.states i.succ)

/-- **Cumulative reward before the first hit.** Sum the state rewards through the path but
exclude its final state. A length-zero path has reward `0`. -/
noncomputable def reward (p : FirstHitPath s T) (M : StateRewardMDP S A) : ℝ≥0∞ :=
  ∑ i : Fin p.length, M.stateReward (p.states i.castSucc)

/-- **Compute a first-hit path weight from its step weights.** In a state-reward MDP `M`
with countable states and finite actions, if the transition probability under `σ` at
step `i` of `p` is `w i` for every step, then the path weight is the product of `w`. -/
theorem weight_eq_prod_of_step_weights (p : FirstHitPath s T) (M : StateRewardMDP S A)
    (σ : M.Scheduler) {w : Fin p.length → ℝ≥0∞}
    (hw : ∀ i : Fin p.length, M.prob (p.states i.castSucc)
      (σ i.val (Fin.take (i.val + 1) (Nat.succ_le_succ i.isLt.le) p.states)).val
      (p.states i.succ) = w i) :
    p.weight M σ = ∏ i, w i := by
  unfold weight
  exact Finset.prod_congr rfl fun i _ => hw i

/-- **A zero-probability step gives zero path weight.** In a state-reward MDP `M` with
countable states and finite actions, if step `i` of the first-hit path `p` has probability
zero under `σ`, the entire path has weight zero. -/
theorem weight_eq_zero_of_step_eq_zero (p : FirstHitPath s T) (M : StateRewardMDP S A)
    (σ : M.Scheduler) (i : Fin p.length)
    (hi : M.prob (p.states i.castSucc)
      (σ i.val (Fin.take (i.val + 1) (Nat.succ_le_succ i.isLt.le) p.states)).val
      (p.states i.succ) = 0) :
    p.weight M σ = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

/-- **Compute a first-hit path reward from its step rewards.** In a state-reward MDP `M`
with countable states and finite actions, suppose `r i` is the reward at the source of
step `i` for a fixed action `a`. Rewards are independent of the action, so the cumulative
reward of `p` is the sum of `r i` over its steps, omitting the final state. -/
theorem reward_eq_sum_of_step_rewards (p : FirstHitPath s T) (M : StateRewardMDP S A)
    (a : A) {r : Fin p.length → ℝ≥0∞}
    (hr : ∀ i : Fin p.length, M.reward (p.states i.castSucc) a = r i) :
    p.reward M = ∑ i, r i := by
  unfold reward
  exact Finset.sum_congr rfl fun i _ => (M.reward_independent _ _ a).trans (hr i)

end FirstHitPath

end Cslib.Algorithms.Lean.MarkovDecision
