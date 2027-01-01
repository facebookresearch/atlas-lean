/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Approximate policy iteration with one feature

Values are approximated by $V_w = w \varphi$ with one feature $\varphi$, and approximate policy
iteration alternates an evaluation, the root $w_\pi$ of the temporal-difference equation
$\sum_s d(s) \varphi(s) ((T_\pi V_w)(s) - V_w(s)) = 0$ with weights $d$ on the states, and the
greedy policy for $V_{w_\pi}$. Does it settle?

* With the same weights for every policy, $d(s)\varphi(s) \ge 0$ for every state, and $A_\pi > 0$
  for every policy, where $A_\pi = \sum_s d(s)\varphi(s)(\varphi(s) - \gamma (P_\pi \varphi)(s))$,
  for any real rewards, transitions and discount: the parameter never decreases, and it stops
  changing after fewer steps than there are policies, at a solution of the projected optimality
  equation $\sum_s d(s)\varphi(s)((T V_w)(s) - V_w(s)) = 0$, whatever the choices among ties.
* With the stationary weights of the current policy, on the process with two states and the feature
  $(1, 2)$ of Example 1 of Bertsekas (2011), Section 3.5, p. 324 (not read; unverified), in its case
  of a parameter $p = 1$ and a cost $c = -1$, with rewards maximized instead of costs minimized, for
  every discount $\gamma$ with $1/2 < \gamma < 1$: approximate policy iteration alternates for ever
  between an optimal policy and a worst one, as in that example. The evaluation of the optimal
  policy is exact in state $0$, which has all the weight, and wrong in state $1$, which has the
  weight $0$: there it is $2/(1 - \gamma)$ instead of $\gamma/(1 - \gamma)$.

The weights of the example change with the policy. With the same weights for every policy, under the
two conditions of the first item, the parameter cannot cycle: it stops changing.

## Main results

* `fixed_weights_policy_iteration`: fixed weights, monotone parameters and the projected optimality
  equation.
* `on_policy_weights_cycle`: the stationary weights, the parameters and the greedy choices in the
  example, and the alternation.
* `on_policy_cycle_values`: the values in the example.

## Implementation notes

The process, the Bellman operators and the values are those of
`CSLibExt.Algorithms.Lean.MDP.ValueIteration`. The temporal-difference function is `tdError`, its
slope `tdSlope` and its root `tdWeight`; the example is `cycleMDP`, the process of Example 1 of
Bertsekas (2011), Section 3.5, p. 324 (not read; unverified), with the feature `cycleFeature` and
the weights `cycleWeights`.

* $F_\pi(w) = b_\pi - A_\pi w$, with $b_\pi = \sum_s d(s)\varphi(s) r(s, \pi(s))$. A greedy policy
  $\pi'$ for $V_w$ has action values at least those of $\pi$ in every state, so
  $F_{\pi'}(w) \ge F_\pi(w)$ since $d\varphi \ge 0$. Hence
  $F_{\pi_{k+1}}(w_{\pi_k}) \ge F_{\pi_k}(w_{\pi_k}) = 0$, and the root $w_{\pi_{k+1}}$ of the
  decreasing function $F_{\pi_{k+1}}$ is at least $w_{\pi_k}$.
* When $w_{\pi_{k+1}} = w_{\pi_k}$, every greedy policy for $V_{w_{\pi_k}}$ has $F = 0$ there, so
  the parameter never moves again. Before that the parameters increase strictly, and distinct
  parameters come from distinct policies, so this happens before the number of policies. At the
  limit, the greedy policy attains $T$ in every state.
* In the example, $A_\pi$ is $1 - \gamma$ or $5/2 - 2\gamma$, $w_\pi$ is $1/(1 - \gamma)$ or $0$,
  and the action values in state $0$ are $1 + \gamma w$ and $2\gamma w$; the values come from the
  Bellman equations.

## References

* D. P. Bertsekas, *Approximate Policy Iteration: A Survey and Some New Methods*, Journal of Control
  Theory and Applications 9 (2011), Section 3.5, Example 1, p. 324, and Proposition 6, p. 326 (not
  read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.PolicyIterationOneFeature

open Finset Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S]

/-! ### Approximate evaluation with one feature -/

/-- **Temporal-difference function with one feature.** Let $S$ be a finite set of states, $A$ a
finite nonempty set of actions, $r(s, a)$ and $P(s, a, s')$ real numbers (rewards and transitions),
$\gamma$ a real number, $d$ and $\varphi$ real functions on $S$ (weights and a feature), and $\pi :
S \to A$ a policy. With $V_w = w \varphi$ and $(T_\pi V)(s) = r(s, \pi(s)) + \gamma \sum_{s'} P(s,
\pi(s), s') V(s')$, $$F_\pi(w) = \sum_s d(s) \varphi(s) \bigl((T_\pi V_w)(s) - V_w(s)\bigr)$$ for $w
\in \mathbb{R}$.

Source: introduced here as notation. -/
noncomputable def tdError (M : MDP S A ℝ) (γ : ℝ) (d φ : S → ℝ) (π : S → A) (w : ℝ) : ℝ :=
  ∑ s, d s * φ s * (policyBellman M γ π (fun s => w * φ s) s - w * φ s)

/-- **Slope of the temporal-difference function with one feature.** Let $S$ be a finite set of
states, $A$ a finite nonempty set of actions, $r(s, a)$ and $P(s, a, s')$ real numbers (rewards and
transitions), $\gamma$ a real number, $d$ and $\varphi$ real functions on $S$ (weights and a
feature), and $\pi : S \to A$ a policy. Then $$A_\pi = \sum_s d(s) \varphi(s) \Bigl(\varphi(s) -
\gamma \sum_{s'} P(s, \pi(s), s') \varphi(s')\Bigr).$$

Source: introduced here as notation. -/
noncomputable def tdSlope (M : MDP S A ℝ) (γ : ℝ) (d φ : S → ℝ) (π : S → A) : ℝ :=
  ∑ s, d s * φ s * (φ s - γ * ∑ s', M.prob s (π s) s' * φ s')

/-- **Approximate evaluation of a policy with one feature.** Let $S$ be a finite set of states, $A$
a finite nonempty set of actions, $r(s, a)$ and $P(s, a, s')$ real numbers (rewards and
transitions), $\gamma$ a real number, $d$ and $\varphi$ real functions on $S$ (weights and a
feature), and $\pi : S \to A$ a policy. Then $w_\pi = b_\pi / A_\pi$, read as $0$ when $A_\pi = 0$,
with $b_\pi = \sum_s d(s)\varphi(s)\, r(s, \pi(s))$ and $A_\pi = \sum_s d(s)\varphi(s)
\bigl(\varphi(s) - \gamma \sum_{s'} P(s, \pi(s), s') \varphi(s')\bigr)$. When $A_\pi \ne 0$, it is
the root $w$ of the temporal-difference equation $\sum_s d(s)\varphi(s) \bigl(r(s, \pi(s)) + \gamma
\sum_{s'} P(s, \pi(s), s')\, w \varphi(s') - w \varphi(s)\bigr) = 0$.

Source: introduced here as notation. -/
noncomputable def tdWeight (M : MDP S A ℝ) (γ : ℝ) (d φ : S → ℝ) (π : S → A) : ℝ :=
  (∑ s, d s * φ s * M.reward s (π s)) / tdSlope M γ d φ π

section Evaluation

variable {M : MDP S A ℝ} {γ : ℝ} {d φ : S → ℝ}

-- `F_π(w) = b_π - A_π w`.
private theorem tdError_eq (π : S → A) (w : ℝ) :
    tdError M γ d φ π w = ∑ s, d s * φ s * M.reward s (π s) - tdSlope M γ d φ π * w := by
  rw [tdError, tdSlope, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp only [policyBellman, qValue]
  have h : ∑ s', M.prob s (π s) s' * (w * φ s') = w * ∑ s', M.prob s (π s) s' * φ s' := by
    rw [mul_sum]
    exact sum_congr rfl fun s' _ => by ring
  rw [h]
  ring

private theorem tdError_tdWeight (π : S → A) (hA : 0 < tdSlope M γ d φ π) :
    tdError M γ d φ π (tdWeight M γ d φ π) = 0 := by
  rw [tdError_eq, tdWeight, mul_div_cancel₀ _ hA.ne', sub_self]

-- The root is unique.
private theorem eq_tdWeight (π : S → A) (hA : 0 < tdSlope M γ d φ π) {w : ℝ}
    (h : tdError M γ d φ π w = 0) : w = tdWeight M γ d φ π := by
  rw [tdError_eq, sub_eq_zero] at h
  rw [tdWeight, h, mul_div_cancel_left₀ _ hA.ne']

-- A nonnegative value of `F_π` at `w` puts `w` below the root.
private theorem le_tdWeight (π : S → A) (hA : 0 < tdSlope M γ d φ π) {w : ℝ}
    (h : 0 ≤ tdError M γ d φ π w) : w ≤ tdWeight M γ d φ π := by
  rw [tdError_eq, sub_nonneg] at h
  rw [tdWeight, le_div_iff₀ hA, mul_comm]
  exact h

-- A policy whose action values against `V_w` are larger in every state has a larger `F(w)`.
private theorem tdError_le_tdError (hdφ : ∀ s, 0 ≤ d s * φ s) {π π' : S → A} {w : ℝ}
    (h : ∀ s, qValue M γ (fun s => w * φ s) s (π s) ≤ qValue M γ (fun s => w * φ s) s (π' s)) :
    tdError M γ d φ π w ≤ tdError M γ d φ π' w := by
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hdφ s)
  simp only [policyBellman]
  linarith [h s]

end Evaluation

/-! ### Fixed weights -/

section Fixed

variable [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ} {d φ : S → ℝ}

-- The best action value against `V` is that of an action that is at least every other.
private theorem bellman_eq_qValue {V : S → ℝ} {s : S} {a : A}
    (h : ∀ b, qValue M γ V s b ≤ qValue M γ V s a) :
    bellman M γ V s = qValue M γ V s a :=
  le_antisymm (sup'_le _ _ fun b _ => h b) (le_sup' _ (mem_univ a))

/-- **With one feature $\varphi$ and the same weights $d$ for every policy, if $d \varphi \ge 0$ and
the temporal-difference function of every policy has a positive slope, approximate policy iteration
never decreases its parameter and stops changing it after fewer steps than there are policies.** Let
$S$ be a finite set of states, $A$ a nonempty finite set of actions, $r(s, a)$ and $P(s, a, s')$
real numbers (rewards and transitions) and $\gamma$ a real number. For a policy $\pi : S \to A$ and
a function $V$ on $S$, let $(T_\pi V)(s) = r(s, \pi(s)) + \gamma \sum_{s'} P(s, \pi(s), s') V(s')$
and $(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')\bigr)$. Values are
approximated by $V_w = w \varphi$, with one feature $\varphi$ and a parameter $w \in \mathbb{R}$,
and weighted by $d(s)$, where $d(s) \varphi(s) \ge 0$ for every state. Let $$F_\pi(w) = \sum_s d(s)
\varphi(s) \bigl((T_\pi V_w)(s) - V_w(s)\bigr),$$ $$A_\pi = \sum_s d(s) \varphi(s)
\bigl(\varphi(s) - \gamma (P_\pi \varphi)(s)\bigr),$$ with $(P_\pi \varphi)(s) = \sum_{s'} P(s,
\pi(s), s') \varphi(s')$, and suppose that $A_\pi > 0$ for every policy $\pi$; then $F_\pi(w) =
\sum_s d(s)\varphi(s) r(s, \pi(s)) - A_\pi w$, and the approximate evaluation of $\pi$ is its root
$w_\pi = \sum_s d(s)\varphi(s) r(s, \pi(s)) / A_\pi$. Let $\pi_0, \pi_1, \dots$ be policies such
that, for every $k$ and every state $s$, the action $\pi_{k+1}(s)$ maximizes $r(s, a) + \gamma
\sum_{s'} P(s, a, s') V_{w_{\pi_k}}(s')$ over the actions $a$, with ties broken in any way. Then:

1. $F_\pi(w_\pi) = 0$ for every policy $\pi$;
2. $w_{\pi_0} \le w_{\pi_1} \le w_{\pi_2} \le \cdots$;
3. there is $k_0$, smaller than the number of policies, with $w_{\pi_k} = w_{\pi_{k_0}}$ for every
   $k \ge k_0$, and $w = w_{\pi_{k_0}}$ solves the projected optimality equation
   $\sum_s d(s) \varphi(s) \bigl((T V_w)(s) - V_w(s)\bigr) = 0$.

So, with one feature and the same weights for every policy, the parameter never decreases, and it
stops changing after fewer steps than there are policies, at a solution of the projected optimality
equation.

Source: derived here. Cycles of the policies of approximate policy iteration with
temporal-difference evaluations, called policy oscillations, are discussed in D. P. Bertsekas,
*Approximate Policy Iteration: A Survey and Some New Methods*, Journal of Control Theory and
Applications 9 (2011) (not read; unverified); a related result, under a monotonicity condition and
with convergence, is its Proposition 6, p. 326 (not read; unverified). -/
theorem fixed_weights_policy_iteration [DecidableEq S] (hdφ : ∀ s, 0 ≤ d s * φ s)
    (hA : ∀ π : S → A, 0 < tdSlope M γ d φ π) (π : ℕ → S → A)
    (hgreedy : ∀ k s a, qValue M γ (fun s => tdWeight M γ d φ (π k) * φ s) s a ≤
      qValue M γ (fun s => tdWeight M γ d φ (π k) * φ s) s (π (k + 1) s)) :
    (∀ π' : S → A, tdError M γ d φ π' (tdWeight M γ d φ π') = 0) ∧
    Monotone (fun k => tdWeight M γ d φ (π k)) ∧
    ∃ k₀ < Fintype.card (S → A), (∀ k, k₀ ≤ k → tdWeight M γ d φ (π k) = tdWeight M γ d φ (π k₀)) ∧
      ∑ s, d s * φ s * (bellman M γ (fun s => tdWeight M γ d φ (π k₀) * φ s) s -
        tdWeight M γ d φ (π k₀) * φ s) = 0 := by
  set w : ℕ → ℝ := fun k => tdWeight M γ d φ (π k) with hw
  -- the greedy step: `F_{π_{k+1}}(w_k) ≥ F_{π_k}(w_k) = 0`
  have hstepF : ∀ k, 0 ≤ tdError M γ d φ (π (k + 1)) (w k) := by
    intro k
    rw [← tdError_tdWeight (π k) (hA (π k))]
    exact tdError_le_tdError hdφ fun s => hgreedy k s (π k s)
  have hstep : ∀ k, w k ≤ w (k + 1) := fun k => le_tdWeight _ (hA _) (hstepF k)
  have hmono : Monotone w := monotone_nat_of_le_succ hstep
  -- once the weight does not move, it never moves again
  have hstable : ∀ k, w (k + 1) = w k → w (k + 2) = w (k + 1) := by
    intro k hk
    have hup : tdError M γ d φ (π (k + 2)) (w k) ≤ 0 := by
      have h1 : tdError M γ d φ (π (k + 2)) (w k) ≤ tdError M γ d φ (π (k + 1)) (w k) :=
        tdError_le_tdError hdφ fun s => hgreedy k s (π (k + 2) s)
      have h2 : tdError M γ d φ (π (k + 1)) (w k) = 0 := by
        rw [← hk]
        exact tdError_tdWeight _ (hA _)
      linarith
    have hlow := hstepF (k + 1)
    rw [hk] at hlow ⊢
    exact (eq_tdWeight _ (hA _) (le_antisymm hup hlow)).symm
  have hconst : ∀ k, w (k + 1) = w k → ∀ j, w (k + j) = w k := by
    intro k hk j
    induction j with
    | zero => rfl
    | succ j ih =>
      have : ∀ i, w (k + i + 1) = w (k + i) := by
        intro i
        induction i with
        | zero => simpa using hk
        | succ i ih' => exact hstable (k + i) ih'
      rw [← add_assoc, this j, ih]
  -- the weight stops moving before the number of policies
  have hexists : ∃ k₀ < Fintype.card (S → A), w (k₀ + 1) = w k₀ := by
    by_contra hne
    simp only [not_exists, not_and] at hne
    set N := Fintype.card (S → A)
    have hlt : ∀ k < N, w k < w (k + 1) := fun k hk =>
      lt_of_le_of_ne (hstep k) (fun h => hne k hk h.symm)
    have hsm : ∀ i j, i < j → j ≤ N → w i < w j := by
      intro i j hij hjN
      induction j with
      | zero => omega
      | succ j ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
        · exact (ih h (by omega)).trans (hlt j (by omega))
        · rw [h]
          exact hlt j (by omega)
    have hinj : Function.Injective fun i : Fin (N + 1) => π i := by
      intro i j hij
      have hwij : w i = w j := by
        change tdWeight M γ d φ (π i) = tdWeight M γ d φ (π j)
        exact congrArg (tdWeight M γ d φ) hij
      by_contra hne'
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with h | h
      · exact (hsm i j h (by omega)).ne hwij
      · exact (hsm j i h (by omega)).ne hwij.symm
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨k₀, hk₀N, hk₀⟩ := hexists
  refine ⟨fun π' => tdError_tdWeight π' (hA π'), hmono, k₀, hk₀N, fun k hk => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hconst k₀ hk₀ j
  · -- at the limit the greedy policy attains the best action value in every state
    have hb : ∀ s, bellman M γ (fun s => w k₀ * φ s) s =
        policyBellman M γ (π (k₀ + 1)) (fun s => w k₀ * φ s) s :=
      fun s => bellman_eq_qValue fun b => hgreedy k₀ s b
    have h0 : tdError M γ d φ (π (k₀ + 1)) (w k₀) = 0 := by
      rw [← hk₀]
      exact tdError_tdWeight _ (hA _)
    rw [tdError] at h0
    rw [← h0]
    refine sum_congr rfl fun s _ => ?_
    rw [hb s]

end Fixed

/-! ### Weights of the current policy: a cycle -/

/-- **A process with two states for approximate policy iteration.** The states and the actions are
$0$ and $1$. In state $0$, action $0$ stays in state $0$ with the reward $1$, and action $1$ goes to
state $1$ with the reward $0$; in state $1$, both actions go to state $0$ with the reward $0$.

Source: the process of Example 1 of D. P. Bertsekas, *Approximate Policy Iteration: A Survey and
Some New Methods*, Journal of Control Theory and Applications 9 (2011), Section 3.5, p. 324 (not
read; unverified), in its case of a parameter $p = 1$ and a cost $c = -1$, with rewards maximized
instead of costs minimized. -/
noncomputable def cycleMDP : MDP (Fin 2) (Fin 2) ℝ where
  reward := ![![1, 0], ![0, 0]]
  prob := ![![![1, 0], ![0, 1]], ![![1, 0], ![1, 0]]]

/-- **The process with two states is stochastic.** In the process with the states $0$ and $1$ and
the actions $0$ and $1$ in which, in state $0$, action $0$ stays in state $0$ and action $1$ goes to
state $1$, and, in state $1$, both actions go to state $0$, the transition probabilities are
nonnegative and sum to $1$ in every state and for every action.

Source: derived here. -/
theorem cycleMDP_stochastic : cycleMDP.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · fin_cases s <;> fin_cases a <;> fin_cases s' <;> simp [cycleMDP]
  · fin_cases s <;> fin_cases a <;> simp [cycleMDP, Fin.sum_univ_two]

/-- **Feature of the example with two states.** The feature $\varphi = (1, 2)$ on the states $0$ and
$1$.

Source: the feature of Example 1 of D. P. Bertsekas, *Approximate Policy Iteration: A Survey and
Some New Methods*, Journal of Control Theory and Applications 9 (2011), Section 3.5, p. 324 (not
read; unverified). -/
noncomputable def cycleFeature : Fin 2 → ℝ := ![1, 2]

/-- **Weights of a policy in the example with two states.** For a policy $\pi$ on the states and
actions $0$ and $1$, the weights are $(1, 0)$ if $\pi$ plays $0$ in state $0$, and $(1/2, 1/2)$
otherwise. In the process with the states $0$ and $1$ and the actions $0$ and $1$ in which, in state
$0$, action $0$ stays in state $0$ and action $1$ goes to state $1$, and, in state $1$, both actions
go to state $0$, they are the stationary distribution of $\pi$.

Source: the weights of Example 1 of D. P. Bertsekas, *Approximate Policy Iteration: A Survey and
Some New Methods*, Journal of Control Theory and Applications 9 (2011), Section 3.5, p. 324 (not
read; unverified): the stationary distribution of the current policy, here in its case of a
parameter $p = 1$. -/
noncomputable def cycleWeights (π : Fin 2 → Fin 2) : Fin 2 → ℝ :=
  if π 0 = 0 then ![1, 0] else ![1 / 2, 1 / 2]

section Cycle

private theorem fin_two (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private theorem prob_one (a s' : Fin 2) :
    cycleMDP.prob 1 a s' = if s' = 0 then 1 else 0 := by
  fin_cases a <;> fin_cases s' <;> simp [cycleMDP]

private theorem reward_one (a : Fin 2) : cycleMDP.reward 1 a = 0 := by
  fin_cases a <;> simp [cycleMDP]

variable {γ : ℝ}

-- The action values in state `0` against `V`.
private theorem qValue_zero_zero (V : Fin 2 → ℝ) : qValue cycleMDP γ V 0 0 = 1 + γ * V 0 := by
  simp [qValue, cycleMDP, Fin.sum_univ_two]

private theorem qValue_zero_one (V : Fin 2 → ℝ) : qValue cycleMDP γ V 0 1 = γ * V 1 := by
  simp [qValue, cycleMDP, Fin.sum_univ_two]

private theorem qValue_one (V : Fin 2 → ℝ) (a : Fin 2) : qValue cycleMDP γ V 1 a = γ * V 0 := by
  simp [qValue, reward_one, prob_one]

private theorem stationary (π : Fin 2 → Fin 2) (s' : Fin 2) :
    ∑ s, cycleWeights π s * cycleMDP.prob s (π s) s' = cycleWeights π s' := by
  rw [Fin.sum_univ_two, prob_one]
  rcases fin_two (π 0) with h | h <;> fin_cases s' <;> simp [cycleWeights, cycleMDP, h]

private theorem tdSlope_zero {π : Fin 2 → Fin 2} (h : π 0 = 0) :
    tdSlope cycleMDP γ (cycleWeights π) cycleFeature π = 1 - γ := by
  simp [tdSlope, cycleWeights, h, Fin.sum_univ_two, cycleMDP, cycleFeature]

private theorem tdSlope_one {π : Fin 2 → Fin 2} (h : π 0 = 1) :
    tdSlope cycleMDP γ (cycleWeights π) cycleFeature π = 5 / 2 - 2 * γ := by
  rcases fin_two (π 1) with h1 | h1 <;>
    simp [tdSlope, cycleWeights, h, h1, Fin.sum_univ_two, cycleMDP, cycleFeature] <;> ring

private theorem tdWeight_zero {π : Fin 2 → Fin 2} (h : π 0 = 0) :
    tdWeight cycleMDP γ (cycleWeights π) cycleFeature π = 1 / (1 - γ) := by
  rw [tdWeight, tdSlope_zero h]
  simp [cycleWeights, h, Fin.sum_univ_two, cycleMDP, cycleFeature]

private theorem tdWeight_one {π : Fin 2 → Fin 2} (h : π 0 = 1) :
    tdWeight cycleMDP γ (cycleWeights π) cycleFeature π = 0 := by
  rw [tdWeight]
  rcases fin_two (π 1) with h1 | h1 <;>
    simp [cycleWeights, h, h1, Fin.sum_univ_two, cycleMDP, cycleFeature]

end Cycle

/-- **On a process with two states and the stationary weights of the current policy, approximate
policy iteration with one feature changes its action in state $0$ at every step, for every discount
strictly between $1/2$ and $1$.** Consider the process with the states $0$ and $1$ and the actions
$0$ and $1$: in state $0$, action $0$ stays in state $0$ with the reward $1$ and action $1$ goes to
state $1$ with the reward $0$; in state $1$, both actions go to state $0$ with the reward $0$. A
policy chooses an action in each state. Values are approximated by $V_w = w \varphi$ with the
feature $\varphi = (1, 2)$. The weights of a policy $\pi$ are $d_\pi = (1, 0)$ if it plays $0$ in
state $0$, and $d_\pi = (1/2, 1/2)$ otherwise. With these weights, let $$A_\pi = \sum_s d_\pi(s)
\varphi(s) \bigl(\varphi(s) - \gamma (P_\pi \varphi)(s)\bigr),$$ with
$(P_\pi V)(s) = \sum_{s'} P(s, \pi(s), s') V(s')$, and let
$w_\pi = \sum_s d_\pi(s) \varphi(s) r(s, \pi(s)) / A_\pi$, the approximate evaluation of $\pi$: the
root of the temporal-difference equation $$\sum_s d_\pi(s) \varphi(s) \bigl(r(s, \pi(s)) + \gamma
(P_\pi V_w)(s) - V_w(s)\bigr) = 0.$$ Let $1/2 < \gamma < 1$. Then:

1. the weights of every policy $\pi$ are its stationary distribution:
   $\sum_s d_\pi(s) P(s, \pi(s), s') = d_\pi(s')$ for every $s'$;
2. $A_\pi > 0$ for every policy $\pi$;
3. a policy $\pi$ that plays $0$ in state $0$ has $w_\pi = 1/(1 - \gamma)$, and against $V_{w_\pi}$
   action $1$ is strictly better than action $0$ in state $0$;
4. a policy $\pi$ that plays $1$ in state $0$ has $w_\pi = 0$, and against $V_{w_\pi}$ action $0$ is
   strictly better than action $1$ in state $0$;
5. if $\pi_0, \pi_1, \dots$ are policies such that, for every $k$ and every state $s$, the action
   $\pi_{k+1}(s)$ maximizes $r(s, a) + \gamma \sum_{s'} P(s, a, s') V_{w_{\pi_k}}(s')$ over the
   actions $a$, then $\pi_{k+1}(0) \ne \pi_k(0)$ for every $k$.

Source: the process, the feature $(1, 2)$, the weights given by the stationary distribution of the
current policy and the cycle of approximate policy iteration between the two policies are Example 1
of D. P. Bertsekas, *Approximate Policy Iteration: A Survey and Some New Methods*, Journal of
Control Theory and Applications 9 (2011), Section 3.5, p. 324 (not read; unverified), there for a
parameter $p$ near $1$, a cost $c$ and a discount above $1/2$; the process here is its case $p = 1$
and $c = -1$, with rewards maximized instead of costs minimized. Derived here: the exact range $1/2
< \gamma < 1$, with the proof. -/
theorem on_policy_weights_cycle {γ : ℝ} (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1) :
    (∀ π s', ∑ s, cycleWeights π s * cycleMDP.prob s (π s) s' = cycleWeights π s') ∧
    (∀ π, 0 < tdSlope cycleMDP γ (cycleWeights π) cycleFeature π) ∧
    (∀ π : Fin 2 → Fin 2, π 0 = 0 →
      tdWeight cycleMDP γ (cycleWeights π) cycleFeature π = 1 / (1 - γ) ∧
      qValue cycleMDP γ (fun s => tdWeight cycleMDP γ (cycleWeights π) cycleFeature π *
          cycleFeature s) 0 0 <
        qValue cycleMDP γ (fun s => tdWeight cycleMDP γ (cycleWeights π) cycleFeature π *
          cycleFeature s) 0 1) ∧
    (∀ π : Fin 2 → Fin 2, π 0 = 1 →
      tdWeight cycleMDP γ (cycleWeights π) cycleFeature π = 0 ∧
      qValue cycleMDP γ (fun s => tdWeight cycleMDP γ (cycleWeights π) cycleFeature π *
          cycleFeature s) 0 1 <
        qValue cycleMDP γ (fun s => tdWeight cycleMDP γ (cycleWeights π) cycleFeature π *
          cycleFeature s) 0 0) ∧
    ∀ π : ℕ → Fin 2 → Fin 2,
      (∀ k s a, qValue cycleMDP γ (fun s => tdWeight cycleMDP γ (cycleWeights (π k))
          cycleFeature (π k) * cycleFeature s) s a ≤
        qValue cycleMDP γ (fun s => tdWeight cycleMDP γ (cycleWeights (π k))
          cycleFeature (π k) * cycleFeature s) s (π (k + 1) s)) →
      ∀ k, π (k + 1) 0 ≠ π k 0 := by
  have h1γ : 0 < 1 - γ := by linarith
  have hslope : ∀ π : Fin 2 → Fin 2, 0 < tdSlope cycleMDP γ (cycleWeights π) cycleFeature π := by
    intro π
    rcases fin_two (π 0) with h | h
    · rw [tdSlope_zero h]; exact h1γ
    · rw [tdSlope_one h]; linarith
  have hgreedy0 : ∀ π : Fin 2 → Fin 2, π 0 = 0 →
      tdWeight cycleMDP γ (cycleWeights π) cycleFeature π = 1 / (1 - γ) ∧
      qValue cycleMDP γ (fun s => tdWeight cycleMDP γ (cycleWeights π) cycleFeature π *
          cycleFeature s) 0 0 <
        qValue cycleMDP γ (fun s => tdWeight cycleMDP γ (cycleWeights π) cycleFeature π *
          cycleFeature s) 0 1 := by
    intro π h
    refine ⟨tdWeight_zero h, ?_⟩
    rw [qValue_zero_zero, qValue_zero_one, tdWeight_zero h]
    simp only [cycleFeature, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← sub_pos]
    have : γ * (1 / (1 - γ) * 2) - (1 + γ * (1 / (1 - γ) * 1)) = (2 * γ - 1) / (1 - γ) := by
      field_simp
      ring
    rw [this]
    exact div_pos (by linarith) h1γ
  have hgreedy1 : ∀ π : Fin 2 → Fin 2, π 0 = 1 →
      tdWeight cycleMDP γ (cycleWeights π) cycleFeature π = 0 ∧
      qValue cycleMDP γ (fun s => tdWeight cycleMDP γ (cycleWeights π) cycleFeature π *
          cycleFeature s) 0 1 <
        qValue cycleMDP γ (fun s => tdWeight cycleMDP γ (cycleWeights π) cycleFeature π *
          cycleFeature s) 0 0 := by
    intro π h
    refine ⟨tdWeight_one h, ?_⟩
    rw [qValue_zero_zero, qValue_zero_one, tdWeight_one h]
    simp
  refine ⟨stationary, hslope, hgreedy0, hgreedy1, fun π hπ k heq => ?_⟩
  rcases fin_two (π k 0) with h | h
  · have hlt := (hgreedy0 (π k) h).2
    have hle := hπ k 0 1
    rw [heq, h] at hle
    linarith
  · have hlt := (hgreedy1 (π k) h).2
    have hle := hπ k 0 0
    rw [heq, h] at hle
    linarith

/-- **On a process with two states, a policy that plays $0$ in state $0$ is optimal, a policy that
plays $1$ there is the worst, and the approximate value of the optimal policy is wrong in state
$1$.** Consider the process with the states $0$ and $1$ and the actions $0$ and $1$: in state $0$,
action $0$ stays in state $0$ with the reward $1$ and action $1$ goes to state $1$ with the reward
$0$; in state $1$, both actions go to state $0$ with the reward $0$. A policy chooses an action in
each state. Let $0 \le \gamma < 1$, let the value $V_\pi$ of a policy $\pi$ be the solution of
$V_\pi(s) = r(s, \pi(s)) + \gamma \sum_{s'} P(s, \pi(s), s') V_\pi(s')$ for every state $s$, and the
optimal value $V^*$ the solution of $V^*(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s')
V^*(s')\bigr)$ for every state $s$. With the feature $\varphi = (1, 2)$ and the weights $(1, 0)$,
the approximate evaluation of a policy that plays $0$ in state $0$ is $w = 1/(1 - \gamma)$. Then:

1. a policy that plays $0$ in state $0$ has the values $1/(1 - \gamma)$ in state $0$ and
   $\gamma/(1 - \gamma)$ in state $1$, while its approximate value $w \varphi(1)$ in state $1$ is
   $2/(1 - \gamma)$;
2. the optimal value is $1/(1 - \gamma)$ in state $0$ and $\gamma/(1 - \gamma)$ in state $1$;
3. a policy that plays $1$ in state $0$ has the value $0$ in both states, and no policy has a
   smaller value in any state.

Source: derived here. The process is that of Example 1 of D. P. Bertsekas, *Approximate Policy
Iteration: A Survey and Some New Methods*, Journal of Control Theory and Applications 9 (2011),
Section 3.5, p. 324 (not read; unverified), in its case of a parameter $p = 1$ and a cost $c = -1$,
with rewards maximized instead of costs minimized. -/
theorem on_policy_cycle_values {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∀ π : Fin 2 → Fin 2, π 0 = 0 →
      policyValue cycleMDP γ cycleMDP_stochastic hγ0 hγ1 π = ![1 / (1 - γ), γ / (1 - γ)] ∧
      tdWeight cycleMDP γ (cycleWeights π) cycleFeature π * cycleFeature 1 = 2 / (1 - γ)) ∧
    optimalValue cycleMDP γ cycleMDP_stochastic hγ0 hγ1 = ![1 / (1 - γ), γ / (1 - γ)] ∧
    ∀ π : Fin 2 → Fin 2, π 0 = 1 →
      policyValue cycleMDP γ cycleMDP_stochastic hγ0 hγ1 π = 0 ∧
      ∀ π' : Fin 2 → Fin 2, policyValue cycleMDP γ cycleMDP_stochastic hγ0 hγ1 π ≤
        policyValue cycleMDP γ cycleMDP_stochastic hγ0 hγ1 π' := by
  have h1γ : 0 < 1 - γ := by linarith
  set Va : Fin 2 → ℝ := ![1 / (1 - γ), γ / (1 - γ)] with hVa
  have hVa0 : Va 0 = 1 / (1 - γ) := rfl
  have hVa1 : Va 1 = γ / (1 - γ) := rfl
  have hpa : ∀ π : Fin 2 → Fin 2, π 0 = 0 →
      policyValue cycleMDP γ cycleMDP_stochastic hγ0 hγ1 π = Va := by
    intro π h
    refine (eq_policyValue_of_policyBellman_eq cycleMDP_stochastic hγ0 hγ1 π
      (funext fun s => ?_)).symm
    rcases fin_two s with rfl | rfl
    · rw [policyBellman, h, qValue_zero_zero, hVa0]
      field_simp
      ring
    · rw [policyBellman, qValue_one, hVa0, hVa1]
      ring
  have hpb : ∀ π : Fin 2 → Fin 2, π 0 = 1 →
      policyValue cycleMDP γ cycleMDP_stochastic hγ0 hγ1 π = 0 := by
    intro π h
    refine (eq_policyValue_of_policyBellman_eq cycleMDP_stochastic hγ0 hγ1 π
      (funext fun s => ?_)).symm
    rcases fin_two s with rfl | rfl
    · rw [policyBellman, h, qValue_zero_one]
      simp
    · rw [policyBellman, qValue_one]
      simp
  have hopt : optimalValue cycleMDP γ cycleMDP_stochastic hγ0 hγ1 = Va := by
    refine (eq_optimalValue_of_bellman_eq cycleMDP_stochastic hγ0 hγ1 (funext fun s => ?_)).symm
    have hsup : bellman cycleMDP γ Va s =
        max (qValue cycleMDP γ Va s 0) (qValue cycleMDP γ Va s 1) := by
      apply le_antisymm
      · refine sup'_le _ _ fun a _ => ?_
        rcases fin_two a with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      · exact max_le (le_sup' _ (mem_univ _)) (le_sup' _ (mem_univ _))
    rw [hsup]
    rcases fin_two s with rfl | rfl
    · rw [qValue_zero_zero, qValue_zero_one, hVa0, hVa1]
      have h1 : 1 + γ * (1 / (1 - γ)) = 1 / (1 - γ) := by field_simp; ring
      have h2 : γ * (γ / (1 - γ)) ≤ 1 / (1 - γ) := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right h1γ]
        nlinarith
      rw [h1, max_eq_left h2]
    · rw [qValue_one, qValue_one, hVa0, hVa1, max_self]
      ring
  refine ⟨fun π h => ⟨hpa π h, ?_⟩, hopt, fun π h => ⟨hpb π h, fun π' => ?_⟩⟩
  · rw [tdWeight_zero h, show cycleFeature 1 = 2 from rfl]
    ring
  · rw [hpb π h]
    rcases fin_two (π' 0) with h' | h'
    · rw [hpa π' h']
      intro s
      rcases fin_two s with rfl | rfl
      · exact div_nonneg zero_le_one h1γ.le
      · exact div_nonneg hγ0 h1γ.le
    · rw [hpb π' h']

end Cslib.MachineLearning.PolicyIterationOneFeature
