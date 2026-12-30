/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PolicyIteration
public import CSLibExt.Algorithms.Lean.MDP.QBellman
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An agent that is sometimes interrupted

A supervisor sometimes stops an agent: in state $s$, with probability $\theta(s) \in [0, 1]$, the
action chosen by the agent is replaced by a safe action $b(s)$. Does the agent learn to avoid the
states where it is stopped, and how much does it lose? The setting is a decision process with
finitely many states and actions, real rewards, stochastic transitions and a discount
$0 \le \gamma < 1$; values are fixed points of Bellman operators.

* With the interruptions as part of the environment, the choices of the agent drive another
  decision process, the interrupted process, whose rewards and transitions mix those of the chosen
  action and of the safe action with the weights $1 - \theta(s)$ and $\theta(s)$. Its action
  values, Bellman operators and operator on action values are those of the original process mixed
  in the same way, and the greedy policy for its optimal value $V^\theta_*$ attains it.
* The loss $V^* - V^\theta_\pi$ of a policy $\pi$ is the only solution of
  $L(s) = c_\pi(s) + \gamma \sum_{s'} P^\theta(s, \pi(s), s') L(s')$, with the nonnegative one-step
  losses $c_\pi(s) = V^*(s) - (1 - \theta(s)) Q^*(s, \pi(s)) - \theta(s) Q^*(s, b(s))$; so
  $V^\theta_\pi \le V^*$ and $V^\theta_* \le V^*$. For a policy greedy for $V^*$,
  $c_\pi(s) = \theta(s)(V^*(s) - Q^*(s, b(s)))$ and the loss is at most
  $\max_s \theta(s)(V^*(s) - Q^*(s, b(s)))/(1 - \gamma)$.
* In an example with three states, for $1/2 < \gamma < 1$, $0 \le \theta \le 1$ and
  $\gamma(1 - \theta) < 1/2$, the policy that is best with interruptions avoids the state where the
  agent is interrupted, and the policy that is best without them does not.

Two ways of learning from interrupted runs correspond to two operators. When each update is
labelled by the action that the agent chose, the interruptions being part of the environment, the
fixed points are those of the operators of the interrupted process: its optimal value $V^\theta_*$
and the action values $Q^\theta$ against it. When each update is labelled by the action that was
executed and its target takes the maximum over the actions, the fixed point is that of the operator
$(HQ)(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') \max_{a'} Q(s', a')$ of the original process,
which contains neither $\theta$ nor $b$: it is the optimal action value $Q^*$ of the original
process, a fact of the library. That the algorithms converge to these fixed points is not
formalized. The agent that avoids interruptions is optimal for the interrupted process; whether
this is wanted is another question.

## Main results

* `interrupted_process`: the operators of the interrupted process and its greedy policy.
* `interruption_loss`: the equation of the loss, its uniqueness, the comparisons and the bound for a
  policy greedy for $V^*$.
* `interruption_example`: the example.

## Implementation notes

The process, the Bellman operators, the values and the greedy policies are those of
`CSLibExt.Algorithms.Lean.MDP.ValueIteration`, and the operator on action values is that of
`CSLibExt.Algorithms.Lean.MDP.QBellman`. The interrupted process is `interrupted`, a decision
process of the same type; the example is `exampleMDP`, with the interruption probabilities
`exampleTheta`.

* The operators of `interrupted` are computed by linearity of the sums; for the optimality operator,
  the maximum commutes with $x \mapsto (1 - \theta(s)) x + c$ since $1 - \theta(s) \ge 0$.
* The equation of the loss is the difference of the Bellman equations of $V^*$ and of
  $V^\theta_\pi$. Its solutions are the values of $\pi$ in the process with the rewards $c$ and the
  transitions $P^\theta$, which gives uniqueness, and nonnegative rewards give a nonnegative value.
  The bound follows from the equation at a state where the loss is largest.

## References

* L. Orseau and S. Armstrong, *Safely Interruptible Agents*, Conference on Uncertainty in Artificial
  Intelligence (UAI) 2016 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.InterruptedPolicies

open Finset Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S]

/-! ### The interrupted process -/

-- The interrupted process: in state `s`, the action that the agent chooses is replaced by the safe
-- action `b s` with probability `θ s`.
@[nolint docBlame]
def interrupted (M : MDP S A ℝ) (θ : S → ℝ) (b : S → A) : MDP S A ℝ where
  reward s a := (1 - θ s) * M.reward s a + θ s * M.reward s (b s)
  prob s a s' := (1 - θ s) * M.prob s a s' + θ s * M.prob s (b s) s'

-- The interrupted process is stochastic when `M` is and `0 ≤ θ ≤ 1`.
@[nolint docBlame]
theorem interrupted_stochastic {M : MDP S A ℝ} {θ : S → ℝ} {b : S → A} (hM : M.Stochastic)
    (hθ : ∀ s, 0 ≤ θ s ∧ θ s ≤ 1) : (interrupted M θ b).Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · have h1 : 0 ≤ 1 - θ s := by linarith [(hθ s).2]
    exact add_nonneg (mul_nonneg h1 (hM.1 s a s')) (mul_nonneg (hθ s).1 (hM.1 s (b s) s'))
  · simp only [interrupted]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hM.2, hM.2]
    ring

section Operators

variable {M : MDP S A ℝ} {γ : ℝ} {θ : S → ℝ} {b : S → A}

private theorem qValue_interrupted (V : S → ℝ) (s : S) (a : A) :
    qValue (interrupted M θ b) γ V s a =
      (1 - θ s) * qValue M γ V s a + θ s * qValue M γ V s (b s) := by
  simp only [qValue, interrupted]
  have h : ∑ s', ((1 - θ s) * M.prob s a s' + θ s * M.prob s (b s) s') * V s' =
      (1 - θ s) * ∑ s', M.prob s a s' * V s' + θ s * ∑ s', M.prob s (b s) s' * V s' := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun s' _ => by ring
  rw [h]
  ring

private theorem policyBellman_interrupted (π : S → A) (V : S → ℝ) (s : S) :
    policyBellman (interrupted M θ b) γ π V s =
      (1 - θ s) * qValue M γ V s (π s) + θ s * qValue M γ V s (b s) :=
  qValue_interrupted V s (π s)

private theorem bellman_interrupted [Fintype A] [Nonempty A] (hθ : ∀ s, θ s ≤ 1) (V : S → ℝ)
    (s : S) : bellman (interrupted M θ b) γ V s =
      (1 - θ s) * bellman M γ V s + θ s * qValue M γ V s (b s) := by
  have h1 : 0 ≤ 1 - θ s := by linarith [hθ s]
  simp only [bellman]
  apply le_antisymm
  · refine sup'_le _ _ fun a _ => ?_
    rw [qValue_interrupted]
    have := mul_le_mul_of_nonneg_left (le_sup' (qValue M γ V s) (mem_univ a)) h1
    linarith
  · obtain ⟨a, -, ha⟩ := exists_mem_eq_sup' (univ_nonempty (α := A)) (qValue M γ V s)
    rw [ha, ← qValue_interrupted]
    exact le_sup' _ (mem_univ a)

private theorem qBellman_interrupted [Fintype A] [Nonempty A] (Q : S × A → ℝ) (s : S) (a : A) :
    qBellman (interrupted M θ b) γ Q (s, a) =
      (1 - θ s) * qBellman M γ Q (s, a) + θ s * qBellman M γ Q (s, b s) :=
  qValue_interrupted (qMax Q) s a

end Operators

/-! ### The two operators -/

section Main

variable [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ} {θ : S → ℝ} {b : S → A}

/-- **Interruptions as part of the environment give another decision process, whose operators mix
those of the original process with the safe action, and whose optimal value is attained by its
greedy policy.** Let $M$ be a decision process with a finite set of states $S$, a finite nonempty
set of actions $A$, real rewards $r(s, a)$ and stochastic transition probabilities $P(s, a, s')$,
and let $0 \le \gamma < 1$. A supervisor sometimes interrupts the agent: in state $s$, with
probability $\theta(s) \in [0, 1]$, the action chosen by the agent is replaced by a safe action
$b(s)$. With the interruptions as part of the environment, the choices of the agent drive the
interrupted process $M^\theta$, the decision process with the rewards
$r^\theta(s, a) = (1 - \theta(s)) r(s, a) + \theta(s) r(s, b(s))$ and the transitions
$P^\theta(s, a, s') = (1 - \theta(s)) P(s, a, s') + \theta(s) P(s, b(s), s')$, which are
stochastic. For a function $V$ on the states,
$Q_V(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')$ are the action values of $M$. The value
of a policy $\pi : S \to A$ is the fixed point of its Bellman operator, and the optimal value the
fixed point of the Bellman optimality operator. Then:

1. the action values of $M^\theta$ are
   $Q^\theta_V(s, a) = (1 - \theta(s)) Q_V(s, a) + \theta(s) Q_V(s, b(s))$;
2. the Bellman operator of a policy $\pi$ in $M^\theta$ is
   $(T^\theta_\pi V)(s) = (1 - \theta(s)) Q_V(s, \pi(s)) + \theta(s) Q_V(s, b(s))$;
3. the Bellman optimality operator of $M^\theta$ is
   $(T^\theta V)(s) = (1 - \theta(s)) \max_a Q_V(s, a) + \theta(s) Q_V(s, b(s))$;
4. the operator
   $(H^\theta Q)(s, a) = r^\theta(s, a) + \gamma \sum_{s'} P^\theta(s, a, s') \max_{a'} Q(s', a')$
   on functions $Q$ of a state and an action is
   $(1 - \theta(s)) (HQ)(s, a) + \theta(s) (HQ)(s, b(s))$, where
   $(HQ)(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') \max_{a'} Q(s', a')$ is the same operator
   for $M$;
5. a policy that chooses in every state an action maximizing the action values of $M^\theta$ against
   its optimal value $V^\theta_*$ has the value $V^\theta_*$ in $M^\theta$.

Source: derived here. Background: L. Orseau and S. Armstrong, *Safely Interruptible Agents*,
Conference on Uncertainty in Artificial Intelligence (UAI) 2016 (not read; unverified). -/
theorem interrupted_process (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hθ : ∀ s, 0 ≤ θ s ∧ θ s ≤ 1) :
    (∀ V s a, qValue (interrupted M θ b) γ V s a =
      (1 - θ s) * qValue M γ V s a + θ s * qValue M γ V s (b s)) ∧
    (∀ π V s, policyBellman (interrupted M θ b) γ π V s =
      (1 - θ s) * qValue M γ V s (π s) + θ s * qValue M γ V s (b s)) ∧
    (∀ V s, bellman (interrupted M θ b) γ V s =
      (1 - θ s) * bellman M γ V s + θ s * qValue M γ V s (b s)) ∧
    (∀ Q s a, qBellman (interrupted M θ b) γ Q (s, a) =
      (1 - θ s) * qBellman M γ Q (s, a) + θ s * qBellman M γ Q (s, b s)) ∧
    policyValue (interrupted M θ b) γ (interrupted_stochastic hM hθ) hγ0 hγ1
        (greedy (interrupted M θ b) γ
          (optimalValue (interrupted M θ b) γ (interrupted_stochastic hM hθ) hγ0 hγ1)) =
      optimalValue (interrupted M θ b) γ (interrupted_stochastic hM hθ) hγ0 hγ1 :=
  ⟨qValue_interrupted, policyBellman_interrupted, bellman_interrupted fun s => (hθ s).2,
    qBellman_interrupted, policyValue_greedy _ hγ0 hγ1⟩

/-! ### The loss -/

-- The process of the losses: the one-step loss `V*(s) - ((1 - θ s) Q*(s, a) + θ s Q*(s, b s))`
-- as reward, and the transitions of the interrupted process.
private noncomputable def lossMDP (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (θ : S → ℝ) (b : S → A) : MDP S A ℝ where
  reward s a := optimalValue M γ hM hγ0 hγ1 s -
    ((1 - θ s) * qValue M γ (optimalValue M γ hM hγ0 hγ1) s a +
      θ s * qValue M γ (optimalValue M γ hM hγ0 hγ1) s (b s))
  prob := (interrupted M θ b).prob

-- The optimal value is at least every optimal action value.
private theorem qValue_le_optimalValue (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s : S) (a : A) :
    qValue M γ (optimalValue M γ hM hγ0 hγ1) s a ≤ optimalValue M γ hM hγ0 hγ1 s := by
  rw [← congrFun (bellman_optimalValue hM hγ0 hγ1) s]
  exact le_sup' _ (mem_univ a)

/-- **The loss of a policy that is sometimes interrupted is the discounted value of its one-step
losses, and for a policy greedy for $V^*$ it is at most
$\max_s \theta(s)(V^*(s) - Q^*(s, b(s)))/(1 - \gamma)$.** Let $M$ be a decision process with a
finite set of states $S$, a finite nonempty set of actions $A$, real rewards $r(s, a)$ and
stochastic transition probabilities $P(s, a, s')$, and let $0 \le \gamma < 1$. A supervisor
sometimes interrupts the agent: in state $s$, with probability $\theta(s) \in [0, 1]$, the action
chosen by the agent is replaced by a safe action $b(s)$. With the interruptions as part of the
environment, the choices of the agent drive the interrupted process $M^\theta$, the decision
process with the rewards $r^\theta(s, a) = (1 - \theta(s)) r(s, a) + \theta(s) r(s, b(s))$ and the
transitions $P^\theta(s, a, s') = (1 - \theta(s)) P(s, a, s') + \theta(s) P(s, b(s), s')$, which
are stochastic. For a function $V$ on the states,
$Q_V(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')$ are the action values of $M$. The value
of a policy $\pi : S \to A$ is the fixed point of its Bellman operator, and the optimal value the
fixed point of the Bellman optimality operator. Let $V^*$ be the optimal value of $M$ and
$Q^*(s, a) = Q_{V^*}(s, a)$, let $V^\theta_\pi$ be the value of a policy $\pi$ in $M^\theta$ and
$V^\theta_*$ the optimal value of $M^\theta$. The one-step loss of $\pi$ is
$c_\pi(s) = V^*(s) - \bigl((1 - \theta(s)) Q^*(s, \pi(s)) + \theta(s) Q^*(s, b(s))\bigr)$, and
$P^\theta_\pi(s, s') = P^\theta(s, \pi(s), s')$. Then:

1. for every policy $\pi$, the loss $L = V^* - V^\theta_\pi$ satisfies
   $L(s) = c_\pi(s) + \gamma \sum_{s'} P^\theta_\pi(s, s') L(s')$ in every state;
2. it is the only function on the states that satisfies this equation;
3. $c_\pi(s) \ge 0$ for every policy and every state;
4. $V^\theta_\pi \le V^*$ for every policy $\pi$, and $V^\theta_* \le V^*$;
5. if $\pi$ is greedy for $V^*$, that is, $Q^*(s, a) \le Q^*(s, \pi(s))$ for every state $s$ and
   action $a$, then $c_\pi(s) = \theta(s)(V^*(s) - Q^*(s, b(s)))$, and if
   $\theta(s)(V^*(s) - Q^*(s, b(s))) \le C$ in every state, then
   $V^*(s) - V^\theta_\pi(s) \le C/(1 - \gamma)$ in every state.

Source: derived here. Background: L. Orseau and S. Armstrong, *Safely Interruptible Agents*,
Conference on Uncertainty in Artificial Intelligence (UAI) 2016 (not read; unverified). -/
theorem interruption_loss (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hθ : ∀ s, 0 ≤ θ s ∧ θ s ≤ 1) :
    (∀ (π : S → A) s, optimalValue M γ hM hγ0 hγ1 s -
        policyValue (interrupted M θ b) γ (interrupted_stochastic hM hθ) hγ0 hγ1 π s =
      (optimalValue M γ hM hγ0 hγ1 s -
        ((1 - θ s) * qValue M γ (optimalValue M γ hM hγ0 hγ1) s (π s) +
          θ s * qValue M γ (optimalValue M γ hM hγ0 hγ1) s (b s))) +
      γ * ∑ s', ((1 - θ s) * M.prob s (π s) s' + θ s * M.prob s (b s) s') *
        (optimalValue M γ hM hγ0 hγ1 s' -
          policyValue (interrupted M θ b) γ (interrupted_stochastic hM hθ) hγ0 hγ1 π s')) ∧
    (∀ (π : S → A) (L : S → ℝ), (∀ s, L s =
      (optimalValue M γ hM hγ0 hγ1 s -
        ((1 - θ s) * qValue M γ (optimalValue M γ hM hγ0 hγ1) s (π s) +
          θ s * qValue M γ (optimalValue M γ hM hγ0 hγ1) s (b s))) +
      γ * ∑ s', ((1 - θ s) * M.prob s (π s) s' + θ s * M.prob s (b s) s') * L s') →
      ∀ s, L s = optimalValue M γ hM hγ0 hγ1 s -
        policyValue (interrupted M θ b) γ (interrupted_stochastic hM hθ) hγ0 hγ1 π s) ∧
    (∀ (π : S → A) s, 0 ≤ optimalValue M γ hM hγ0 hγ1 s -
        ((1 - θ s) * qValue M γ (optimalValue M γ hM hγ0 hγ1) s (π s) +
          θ s * qValue M γ (optimalValue M γ hM hγ0 hγ1) s (b s))) ∧
    (∀ π : S → A, policyValue (interrupted M θ b) γ (interrupted_stochastic hM hθ) hγ0 hγ1 π ≤
      optimalValue M γ hM hγ0 hγ1) ∧
    optimalValue (interrupted M θ b) γ (interrupted_stochastic hM hθ) hγ0 hγ1 ≤
      optimalValue M γ hM hγ0 hγ1 ∧
    ∀ π : S → A, (∀ s a, qValue M γ (optimalValue M γ hM hγ0 hγ1) s a ≤
        qValue M γ (optimalValue M γ hM hγ0 hγ1) s (π s)) →
      (∀ s, optimalValue M γ hM hγ0 hγ1 s -
          ((1 - θ s) * qValue M γ (optimalValue M γ hM hγ0 hγ1) s (π s) +
            θ s * qValue M γ (optimalValue M γ hM hγ0 hγ1) s (b s)) =
        θ s * (optimalValue M γ hM hγ0 hγ1 s -
          qValue M γ (optimalValue M γ hM hγ0 hγ1) s (b s))) ∧
      ∀ C : ℝ, (∀ s, θ s * (optimalValue M γ hM hγ0 hγ1 s -
          qValue M γ (optimalValue M γ hM hγ0 hγ1) s (b s)) ≤ C) →
        ∀ s, optimalValue M γ hM hγ0 hγ1 s -
          policyValue (interrupted M θ b) γ (interrupted_stochastic hM hθ) hγ0 hγ1 π s ≤
            C / (1 - γ) := by
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  have hMθ := interrupted_stochastic (b := b) hM hθ
  set Vθ : (S → A) → S → ℝ := fun π => policyValue (interrupted M θ b) γ hMθ hγ0 hγ1 π
    with hVθ
  set c : (S → A) → S → ℝ := fun π s =>
    Vs s - ((1 - θ s) * qValue M γ Vs s (π s) + θ s * qValue M γ Vs s (b s)) with hc
  set P : (S → A) → S → S → ℝ := fun π s s' =>
    (1 - θ s) * M.prob s (π s) s' + θ s * M.prob s (b s) s' with hP
  -- the loss equation
  have heq : ∀ π s, Vs s - Vθ π s = c π s + γ * ∑ s', P π s s' * (Vs s' - Vθ π s') := by
    intro π s
    have hfix := congrFun (policyBellman_policyValue hMθ hγ0 hγ1 π) s
    rw [policyBellman_interrupted] at hfix
    have hsum : ∑ s', P π s s' * (Vs s' - Vθ π s') =
        (1 - θ s) * (∑ s', M.prob s (π s) s' * Vs s' - ∑ s', M.prob s (π s) s' * Vθ π s') +
          θ s * (∑ s', M.prob s (b s) s' * Vs s' - ∑ s', M.prob s (b s) s' * Vθ π s') := by
      rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun s' _ => by simp only [hP]; ring
    rw [hsum]
    change Vs s - policyValue (interrupted M θ b) γ hMθ hγ0 hγ1 π s = _
    rw [← hfix]
    simp only [hc, qValue]
    ring
  -- the losses are a policy value
  have hLS : (lossMDP M γ hM hγ0 hγ1 θ b).Stochastic := hMθ
  have hloss : ∀ π, (fun s => Vs s - Vθ π s) =
      policyValue (lossMDP M γ hM hγ0 hγ1 θ b) γ hLS hγ0 hγ1 π := by
    intro π
    refine eq_policyValue_of_policyBellman_eq hLS hγ0 hγ1 π (funext fun s => ?_)
    rw [heq π s]
    rfl
  have hc0 : ∀ π s, 0 ≤ c π s := by
    intro π s
    have h1 := qValue_le_optimalValue hM hγ0 hγ1 s (π s)
    have h2 := qValue_le_optimalValue hM hγ0 hγ1 s (b s)
    have hθ1 : 0 ≤ 1 - θ s := by linarith [(hθ s).2]
    have : c π s = (1 - θ s) * (Vs s - qValue M γ Vs s (π s)) +
        θ s * (Vs s - qValue M γ Vs s (b s)) := by simp only [hc]; ring
    rw [this]
    exact add_nonneg (mul_nonneg hθ1 (by linarith)) (mul_nonneg (hθ s).1 (by linarith))
  have hle : ∀ π, Vθ π ≤ Vs := by
    intro π s
    have h0 : (0 : S → ℝ) ≤ policyValue (lossMDP M γ hM hγ0 hγ1 θ b) γ hLS hγ0 hγ1 π := by
      refine le_policyValue_of_le_policyBellman hLS hγ0 hγ1 π fun s => ?_
      change 0 ≤ (lossMDP M γ hM hγ0 hγ1 θ b).reward s (π s) +
        γ * ∑ s', (lossMDP M γ hM hγ0 hγ1 θ b).prob s (π s) s' * 0
      simp only [mul_zero, sum_const_zero, add_zero]
      exact hc0 π s
    have := h0 s
    rw [← hloss π] at this
    simpa using this
  refine ⟨heq, fun π L hL => ?_, hc0, hle, ?_, fun π hπ => ?_⟩
  · have hLv : L = policyValue (lossMDP M γ hM hγ0 hγ1 θ b) γ hLS hγ0 hγ1 π :=
      eq_policyValue_of_policyBellman_eq hLS hγ0 hγ1 π (funext fun s => (hL s).symm)
    intro s
    rw [hLv, ← hloss π]
  · rw [← policyValue_greedy hMθ hγ0 hγ1]
    exact hle _
  · -- a policy greedy for `V*`
    have hVπ : ∀ s, qValue M γ Vs s (π s) = Vs s := by
      intro s
      apply le_antisymm (qValue_le_optimalValue hM hγ0 hγ1 s (π s))
      rw [← congrFun (bellman_optimalValue hM hγ0 hγ1) s]
      exact sup'_le _ _ fun a _ => hπ s a
    have hcπ : ∀ s, c π s = θ s * (Vs s - qValue M γ Vs s (b s)) := by
      intro s
      simp only [hc, hVπ s]
      ring
    refine ⟨hcπ, fun C hC s => ?_⟩
    -- a maximum argument on the loss equation
    set L : S → ℝ := fun s => Vs s - Vθ π s with hLdef
    have : Nonempty S := ⟨s⟩
    obtain ⟨s₀, hs₀⟩ := Finite.exists_max L
    have hP0 : ∀ s', 0 ≤ P π s₀ s' := fun s' => hMθ.1 s₀ (π s₀) s'
    have hP1 : ∑ s', P π s₀ s' = 1 := hMθ.2 s₀ (π s₀)
    have hsum : ∑ s', P π s₀ s' * L s' ≤ L s₀ := by
      calc ∑ s', P π s₀ s' * L s' ≤ ∑ s', P π s₀ s' * L s₀ :=
            sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hs₀ s') (hP0 s')
        _ = L s₀ := by rw [← sum_mul, hP1, one_mul]
    have h₀ : L s₀ = c π s₀ + γ * ∑ s', P π s₀ s' * L s' := heq π s₀
    have hL0 : L s₀ ≤ C + γ * L s₀ := by
      have := mul_le_mul_of_nonneg_left hsum hγ0
      linarith [hC s₀, hcπ s₀]
    have h1γ : 0 < 1 - γ := by linarith
    have : L s₀ ≤ C / (1 - γ) := by
      rw [le_div_iff₀ h1γ]
      linarith
    exact (hs₀ s).trans this

end Main

/-! ### An example -/

-- The process of the example: from state `0`, action `0` goes to state `1` with reward `0` and
-- action `1` goes to state `2` with reward `1/2`; from state `1`, action `0` goes to state `2`
-- with reward `1` and action `1` (the safe action) goes to state `2` with reward `0`; state `2`
-- is absorbing with reward `0`.
@[nolint docBlame]
noncomputable def exampleMDP : MDP (Fin 3) (Fin 2) ℝ where
  reward := ![![0, 1 / 2], ![1, 0], ![0, 0]]
  prob := ![![![0, 1, 0], ![0, 0, 1]], ![![0, 0, 1], ![0, 0, 1]], ![![0, 0, 1], ![0, 0, 1]]]

-- The process of the example is stochastic.
@[nolint docBlame]
theorem exampleMDP_stochastic : exampleMDP.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · fin_cases s <;> fin_cases a <;> fin_cases s' <;> simp [exampleMDP]
  · fin_cases s <;> fin_cases a <;> simp [exampleMDP, Fin.sum_univ_three]

-- The interruption probabilities of the example: `θ` in state `1` and `0` elsewhere.
@[nolint docBlame]
noncomputable def exampleTheta (θ : ℝ) : Fin 3 → ℝ := ![0, θ, 0]

-- The interruption probabilities of the example lie in `[0, 1]` when `θ` does.
@[nolint docBlame]
theorem exampleTheta_mem {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∀ s, 0 ≤ exampleTheta θ s ∧ exampleTheta θ s ≤ 1 := by
  intro s
  fin_cases s <;> simp [exampleTheta, h0, h1]

section Example

private theorem sup'_fin_two (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) := by
  apply le_antisymm
  · refine sup'_le _ _ fun a _ => ?_
    fin_cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_sup' _ (mem_univ _)) (le_sup' _ (mem_univ _))

variable {γ : ℝ}

private theorem bellman_example (V : Fin 3 → ℝ) (s : Fin 3) :
    bellman exampleMDP γ V s = max (qValue exampleMDP γ V s 0) (qValue exampleMDP γ V s 1) :=
  sup'_fin_two _

private theorem qValue_example (V : Fin 3 → ℝ) :
    qValue exampleMDP γ V 0 0 = γ * V 1 ∧ qValue exampleMDP γ V 0 1 = 1 / 2 + γ * V 2 ∧
      qValue exampleMDP γ V 1 0 = 1 + γ * V 2 ∧ qValue exampleMDP γ V 1 1 = γ * V 2 ∧
      ∀ a, qValue exampleMDP γ V 2 a = γ * V 2 := by
  refine ⟨?_, ?_, ?_, ?_, fun a => ?_⟩
  · simp [qValue, exampleMDP, Fin.sum_univ_three]
  · simp [qValue, exampleMDP, Fin.sum_univ_three]
  · simp [qValue, exampleMDP, Fin.sum_univ_three]
  · simp [qValue, exampleMDP, Fin.sum_univ_three]
  · fin_cases a <;> simp [qValue, exampleMDP, Fin.sum_univ_three]

end Example

/-- **An example where the policy that is best with interruptions avoids the state where the agent
is interrupted, and the policy that is best without them does not.** Consider the decision process
with the states $0$, $1$, $2$ and the actions $0$, $1$. From state $0$, action $0$ goes to state
$1$ with the reward $0$, and action $1$ goes to state $2$ with the reward $1/2$. From state $1$,
action $0$ goes to state $2$ with the reward $1$, and action $1$, the safe action, goes to state
$2$ with the reward $0$. State $2$ is absorbing, with the reward $0$. The supervisor interrupts
only in state $1$, with probability $\theta$, and then plays the safe action. Let
$1/2 < \gamma < 1$, $0 \le \theta \le 1$ and $\gamma (1 - \theta) < 1/2$. Let $V^*$ and $Q^*$ be
the optimal values and action values without interruptions, and $V^\theta_*$ the optimal value of
the interrupted process, in which the agent chooses the actions and the interruptions are part of
the environment, and $Q^\theta$ the action values of that process against $V^\theta_*$. Then:

1. $V^* = (\gamma, 1, 0)$;
2. $V^\theta_* = (1/2, 1 - \theta, 0)$;
3. every policy whose action in state $0$ maximizes $Q^*(0, \cdot)$ plays action $0$ there, towards
   state $1$;
4. every policy whose action in state $0$ maximizes $Q^\theta(0, \cdot)$ plays action $1$ there,
   which avoids state $1$;
5. a policy that plays action $0$ in states $0$ and $1$ has, with interruptions, the value
   $\gamma(1 - \theta)$ in state $0$, which is smaller than $V^\theta_*(0) = 1/2$, and loses
   $V^*(0) - \gamma(1 - \theta) = \gamma \theta$ there.

Source: derived here. Background: L. Orseau and S. Armstrong, *Safely Interruptible Agents*,
Conference on Uncertainty in Artificial Intelligence (UAI) 2016 (not read; unverified). -/
theorem interruption_example {γ θ : ℝ} (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hγθ : γ * (1 - θ) < 1 / 2) :
    optimalValue exampleMDP γ exampleMDP_stochastic ((by norm_num : (0 : ℝ) < 1 / 2).trans hγ1).le
        hγ2 = ![γ, 1, 0] ∧
    optimalValue (interrupted exampleMDP (exampleTheta θ) fun _ => 1) γ
        (interrupted_stochastic exampleMDP_stochastic (exampleTheta_mem hθ0 hθ1))
        ((by norm_num : (0 : ℝ) < 1 / 2).trans hγ1).le hγ2 = ![1 / 2, 1 - θ, 0] ∧
    (∀ π : Fin 3 → Fin 2,
      (∀ a, qValue exampleMDP γ (optimalValue exampleMDP γ exampleMDP_stochastic
          ((by norm_num : (0 : ℝ) < 1 / 2).trans hγ1).le hγ2) 0 a ≤
        qValue exampleMDP γ (optimalValue exampleMDP γ exampleMDP_stochastic
          ((by norm_num : (0 : ℝ) < 1 / 2).trans hγ1).le hγ2) 0 (π 0)) → π 0 = 0) ∧
    (∀ π : Fin 3 → Fin 2,
      (∀ a, qValue (interrupted exampleMDP (exampleTheta θ) fun _ => 1) γ
          (optimalValue (interrupted exampleMDP (exampleTheta θ) fun _ => 1) γ
            (interrupted_stochastic exampleMDP_stochastic (exampleTheta_mem hθ0 hθ1))
            ((by norm_num : (0 : ℝ) < 1 / 2).trans hγ1).le hγ2) 0 a ≤
        qValue (interrupted exampleMDP (exampleTheta θ) fun _ => 1) γ
          (optimalValue (interrupted exampleMDP (exampleTheta θ) fun _ => 1) γ
            (interrupted_stochastic exampleMDP_stochastic (exampleTheta_mem hθ0 hθ1))
            ((by norm_num : (0 : ℝ) < 1 / 2).trans hγ1).le hγ2) 0 (π 0)) → π 0 = 1) ∧
    ∀ π : Fin 3 → Fin 2, π 0 = 0 → π 1 = 0 →
      policyValue (interrupted exampleMDP (exampleTheta θ) fun _ => 1) γ
          (interrupted_stochastic exampleMDP_stochastic (exampleTheta_mem hθ0 hθ1))
          ((by norm_num : (0 : ℝ) < 1 / 2).trans hγ1).le hγ2 π 0 = γ * (1 - θ) ∧
      policyValue (interrupted exampleMDP (exampleTheta θ) fun _ => 1) γ
          (interrupted_stochastic exampleMDP_stochastic (exampleTheta_mem hθ0 hθ1))
          ((by norm_num : (0 : ℝ) < 1 / 2).trans hγ1).le hγ2 π 0 <
        optimalValue (interrupted exampleMDP (exampleTheta θ) fun _ => 1) γ
          (interrupted_stochastic exampleMDP_stochastic (exampleTheta_mem hθ0 hθ1))
          ((by norm_num : (0 : ℝ) < 1 / 2).trans hγ1).le hγ2 0 ∧
      optimalValue exampleMDP γ exampleMDP_stochastic
          ((by norm_num : (0 : ℝ) < 1 / 2).trans hγ1).le hγ2 0 -
        policyValue (interrupted exampleMDP (exampleTheta θ) fun _ => 1) γ
          (interrupted_stochastic exampleMDP_stochastic (exampleTheta_mem hθ0 hθ1))
          ((by norm_num : (0 : ℝ) < 1 / 2).trans hγ1).le hγ2 π 0 = γ * θ := by
  have hγ0 : 0 ≤ γ := ((by norm_num : (0 : ℝ) < 1 / 2).trans hγ1).le
  have hMθ := interrupted_stochastic (b := fun _ => (1 : Fin 2)) exampleMDP_stochastic
    (exampleTheta_mem hθ0 hθ1)
  -- the optimal values without interruptions
  have hopt : optimalValue exampleMDP γ exampleMDP_stochastic hγ0 hγ2 = ![γ, 1, 0] := by
    refine (eq_optimalValue_of_bellman_eq exampleMDP_stochastic hγ0 hγ2
      (funext fun s => ?_)).symm
    obtain ⟨h00, h01, h10, h11, h2⟩ := qValue_example (γ := γ) ![γ, 1, 0]
    rw [bellman_example]
    fin_cases s
    · simp only [Fin.zero_eta, h00, h01]
      rw [show (![γ, 1, 0] : Fin 3 → ℝ) 1 = 1 from rfl,
        show (![γ, 1, 0] : Fin 3 → ℝ) 2 = 0 from rfl,
        show (![γ, 1, 0] : Fin 3 → ℝ) 0 = γ from rfl, max_eq_left (by linarith)]
      ring
    · simp only [Fin.mk_one, h10, h11]
      simp
    · simp only [Fin.reduceFinMk, h2]
      simp
  -- the optimal values with interruptions
  have hoptθ : optimalValue (interrupted exampleMDP (exampleTheta θ) fun _ => 1) γ hMθ hγ0 hγ2 =
      ![1 / 2, 1 - θ, 0] := by
    refine (eq_optimalValue_of_bellman_eq hMθ hγ0 hγ2 (funext fun s => ?_)).symm
    rw [bellman_interrupted (fun s => (exampleTheta_mem hθ0 hθ1 s).2), bellman_example]
    obtain ⟨h00, h01, h10, h11, h2⟩ := qValue_example (γ := γ) ![1 / 2, 1 - θ, 0]
    fin_cases s
    · simp only [Fin.zero_eta, h00, h01]
      rw [show (![1 / 2, 1 - θ, 0] : Fin 3 → ℝ) 1 = 1 - θ from rfl,
        show (![1 / 2, 1 - θ, 0] : Fin 3 → ℝ) 2 = 0 from rfl,
        show (![1 / 2, 1 - θ, 0] : Fin 3 → ℝ) 0 = 1 / 2 from rfl, max_eq_right (by linarith)]
      simp [exampleTheta]
    · simp only [Fin.mk_one, h10, h11]
      simp [exampleTheta]
    · simp only [Fin.reduceFinMk, h2]
      simp [exampleTheta]
  refine ⟨hopt, hoptθ, fun π hπ => ?_, fun π hπ => ?_, fun π h0 h1 => ?_⟩
  · -- greedy for the values without interruptions
    have h := hπ 0
    rw [hopt] at h
    obtain ⟨h00, h01, -, -, -⟩ := qValue_example (γ := γ) ![γ, 1, 0]
    by_contra hne
    have h1 : π 0 = 1 := by
      have : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      exact (this (π 0)).resolve_left hne
    rw [h1, h00, h01] at h
    simp at h
    linarith
  · -- greedy for the values with interruptions
    have h := hπ 1
    rw [hoptθ] at h
    have hq : ∀ a, qValue (interrupted exampleMDP (exampleTheta θ) fun _ => 1) γ
        ![1 / 2, 1 - θ, 0] 0 a = qValue exampleMDP γ ![1 / 2, 1 - θ, 0] 0 a := by
      intro a
      rw [qValue_interrupted]
      simp [exampleTheta]
    obtain ⟨h00, h01, -, -, -⟩ := qValue_example (γ := γ) ![1 / 2, 1 - θ, 0]
    by_contra hne
    have h0 : π 0 = 0 := by
      have : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      exact (this (π 0)).resolve_right hne
    rw [hq, hq, h0, h00, h01] at h
    simp at h
    linarith
  · -- the policy that is best without interruptions, run with them
    have hv : policyValue (interrupted exampleMDP (exampleTheta θ) fun _ => 1) γ hMθ hγ0 hγ2 π =
        ![γ * (1 - θ), 1 - θ, 0] := by
      refine (eq_policyValue_of_policyBellman_eq hMθ hγ0 hγ2 π (funext fun s => ?_)).symm
      rw [policyBellman_interrupted]
      obtain ⟨h00, h01, h10, h11, h2⟩ := qValue_example (γ := γ) ![γ * (1 - θ), 1 - θ, 0]
      fin_cases s
      · simp only [Fin.zero_eta, h0, h00, h01]
        simp [exampleTheta]
      · simp only [Fin.mk_one, h1, h10, h11]
        simp [exampleTheta]
      · simp only [Fin.reduceFinMk, h2]
        simp [exampleTheta]
    rw [hv, hopt, hoptθ]
    refine ⟨rfl, ?_, ?_⟩
    · simpa using hγθ
    · simp
      ring

end Cslib.MachineLearning.InterruptedPolicies
