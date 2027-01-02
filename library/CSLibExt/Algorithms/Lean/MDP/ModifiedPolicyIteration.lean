/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ApproximateValueIteration
public import CSLibExt.Algorithms.Lean.MDP.PolicyIteration

/-!
# Modified policy iteration

Modified policy iteration with `m` evaluation steps interleaves a greedy step and a partial
evaluation: from a value estimate `V k` it takes a policy `π (k + 1)` greedy for `V k`, then
applies the Bellman operator of `π (k + 1)` to `V k` exactly `m` times. With `m = 1` it is value
iteration (`modifiedPolicyIteration_one`); as `m` grows the evaluation step approaches the exact
policy evaluation of policy iteration.

Started from an estimate `V 0` with `V 0 ≤ T (V 0)`, where `T` is the Bellman optimality operator,
the iterates increase, each lies below its Bellman image, they stay between the value-iteration
iterates `T^k (V 0)` and the optimal value `V*`, and therefore `V* - V k ≤ γ^k ‖V* - V 0‖∞`:
modified policy iteration converges at least as fast as value iteration.

## Main definitions and statements

* `modifiedPolicyIteration M γ m k V`: the `k`-th iterate of modified policy iteration with `m`
  evaluation steps from `V`.
* `modifiedPolicyIteration_spec`: monotonicity, the sandwich `T^k (V 0) ≤ V k ≤ V*` and the rate.

## Implementation notes

The greedy policy is `main`'s `greedy`, whose Bellman operator agrees with `T` at the current
estimate (`policyBellman_greedy`). When `W ≤ T W`, the iterates of that policy's Bellman operator
from `W` increase (Mathlib's `Monotone.monotone_iterate_of_le_map`), so `m ≥ 1` of them land above
`T W` and below their own Bellman image. The rate compares with value iteration, whose rate is
`main`'s approximate value iteration bound with zero one-step error,
`dist_optimalValue_approximateValueIteration_le`. The rate for exact policy iteration is `main`'s
approximate policy iteration bound with zero evaluation error,
`optimalValue_sub_policyValue_approxPI_le`, and is not restated here.

## References

* M. L. Puterman and M. C. Shin, *Modified Policy Iteration Algorithms for Discounted Markov
  Decision Problems*, Management Science, 1978 (not read; unverified), as background.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A K : Type*} [Fintype S] [Fintype A] [Nonempty A]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Modified policy iteration.** Let $M$ be a Markov decision process with finitely many
states, a nonempty finite set of actions, and rewards $r(s,a)$ and transition probabilities
$P(s,a,s')$ in a field $K$ with a linear order, let $\gamma \in K$ be a discount factor and $m$ a
natural number. Modified policy iteration with $m$ evaluation steps sends an estimate
$V_0 : S \to K$ to the sequence defined by
$V_{k+1} = (T^{\pi_{k+1}})^m V_k$, where $\pi_{k+1}$ is a fixed choice of policy greedy for $V_k$
(in each state $s$ it takes an action maximizing $r(s,a) + \gamma \sum_{s'} P(s,a,s') V_k(s')$)
and $(T^{\pi})^m$ applies the Bellman operator of $\pi$,
$V \mapsto \bigl(s \mapsto r(s,\pi(s)) + \gamma \sum_{s'} P(s,\pi(s),s') V(s')\bigr)$, $m$
times. For $m = 1$ this is value iteration.

Source: introduced here. Background: M. L. Puterman and M. C. Shin, *Modified Policy Iteration
Algorithms for Discounted Markov Decision Problems*, Management Science, 1978 (not read;
unverified). -/
noncomputable def modifiedPolicyIteration (M : MDP S A K) (γ : K) (m k : ℕ) (V : S → K) : S → K :=
  (fun W => (policyBellman M γ (greedy M γ W))^[m] W)^[k] V

variable {M : MDP S A K} {γ : K}

omit [IsStrictOrderedRing K] in
-- One more step of modified policy iteration.
theorem modifiedPolicyIteration_succ (m k : ℕ) (V : S → K) :
    modifiedPolicyIteration M γ m (k + 1) V =
      (policyBellman M γ (greedy M γ (modifiedPolicyIteration M γ m k V)))^[m]
        (modifiedPolicyIteration M γ m k V) := by
  simp only [modifiedPolicyIteration, Function.iterate_succ_apply']

omit [IsStrictOrderedRing K] in
-- With one evaluation step, modified policy iteration is value iteration.
theorem modifiedPolicyIteration_one (k : ℕ) (V : S → K) :
    modifiedPolicyIteration M γ 1 k V = valueIteration M γ k V := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [modifiedPolicyIteration_succ, Function.iterate_one, policyBellman_greedy, ih,
        valueIteration, valueIteration, Function.iterate_succ_apply']

-- One step of modified policy iteration from `W ≤ T W` (with `m ≥ 1`): the new estimate lies
-- above `T W` (hence above `W`) and below its own Bellman image.
private theorem step_spec (hM : M.Stochastic) (hγ : 0 ≤ γ) {m : ℕ} (hm : 1 ≤ m) {W : S → K}
    (h : W ≤ bellman M γ W) :
    bellman M γ W ≤ (policyBellman M γ (greedy M γ W))^[m] W ∧
      (policyBellman M γ (greedy M γ W))^[m] W ≤
        bellman M γ ((policyBellman M γ (greedy M γ W))^[m] W) := by
  set π := greedy M γ W
  have hπ : policyBellman M γ π W = bellman M γ W := policyBellman_greedy W
  have h' : W ≤ policyBellman M γ π W := hπ ▸ h
  -- From `W ≤ T^π W`, the iterates of `T^π` from `W` increase.
  have hmono : Monotone fun j => (policyBellman M γ π)^[j] W :=
    Monotone.monotone_iterate_of_le_map (fun _ _ hVW => policyBellman_mono hM hγ π hVW) h'
  refine ⟨?_, ?_⟩
  · have h1 : (policyBellman M γ π)^[1] W ≤ (policyBellman M γ π)^[m] W := hmono hm
    rwa [Function.iterate_one, hπ] at h1
  · have h2 : (policyBellman M γ π)^[m] W ≤ (policyBellman M γ π)^[m + 1] W :=
      hmono (Nat.le_succ m)
    rw [Function.iterate_succ_apply'] at h2
    exact h2.trans (policyBellman_le_bellman π _)

/-! ### Convergence -/

variable {M : MDP S A ℝ} {γ : ℝ}

/-- **Modified policy iteration converges monotonically, at least as fast as value iteration.**
Let $M$ be a Markov decision process with finitely many states, a nonempty finite set of actions,
real rewards $r(s,a)$ and transition probabilities $P(s,a,s')$ that are nonnegative and sum to $1$
over $s'$, let $0 \le \gamma < 1$, and let $T$ be the Bellman optimality operator,
$(TV)(s) = \max_a \bigl(r(s,a) + \gamma \sum_{s'} P(s,a,s') V(s')\bigr)$, with optimal value
$V^*$. Let $m \ge 1$ and let $V_k$ be the iterates of modified policy iteration with $m$
evaluation steps from an estimate $V_0$ with $V_0 \le T V_0$ (in every state). Then for every
$k$:

1. $V_k \le V_{k+1}$ and $V_k \le T V_k$;
2. $T^k V_0 \le V_k \le V^*$, where $T^k V_0$ is the $k$-th iterate of value iteration from $V_0$;
3. $0 \le V^*(s) - V_k(s) \le \gamma^k \lVert V^* - V_0 \rVert_\infty$ for every state $s$.

Source: derived here. Background: M. L. Puterman and M. C. Shin, *Modified Policy Iteration
Algorithms for Discounted Markov Decision Problems*, Management Science, 1978 (not read;
unverified). -/
theorem modifiedPolicyIteration_spec (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {m : ℕ}
    (hm : 1 ≤ m) {V₀ : S → ℝ} (h₀ : V₀ ≤ bellman M γ V₀) (k : ℕ) :
    (modifiedPolicyIteration M γ m k V₀ ≤ modifiedPolicyIteration M γ m (k + 1) V₀ ∧
      modifiedPolicyIteration M γ m k V₀ ≤ bellman M γ (modifiedPolicyIteration M γ m k V₀)) ∧
    (valueIteration M γ k V₀ ≤ modifiedPolicyIteration M γ m k V₀ ∧
      modifiedPolicyIteration M γ m k V₀ ≤ optimalValue M γ hM hγ0 hγ1) ∧
    ∀ s, 0 ≤ optimalValue M γ hM hγ0 hγ1 s - modifiedPolicyIteration M γ m k V₀ s ∧
      optimalValue M γ hM hγ0 hγ1 s - modifiedPolicyIteration M γ m k V₀ s ≤
        γ ^ k * dist (optimalValue M γ hM hγ0 hγ1) V₀ := by
  set V : ℕ → S → ℝ := fun j => modifiedPolicyIteration M γ m j V₀ with hV
  -- Every iterate lies below its Bellman image.
  have hle : ∀ j, V j ≤ bellman M γ (V j) := by
    intro j
    induction j with
    | zero => exact h₀
    | succ j ih =>
        simp only [hV, modifiedPolicyIteration_succ] at ih ⊢
        exact (step_spec hM hγ0 hm ih).2
  -- Each step lies above the Bellman image of the previous iterate.
  have hstep : ∀ j, bellman M γ (V j) ≤ V (j + 1) := by
    intro j
    simp only [hV, modifiedPolicyIteration_succ]
    exact (step_spec hM hγ0 hm (hle j)).1
  -- A value below its Bellman image lies below the optimal value.
  have hopt : ∀ W : S → ℝ, W ≤ bellman M γ W → W ≤ optimalValue M γ hM hγ0 hγ1 := by
    intro W hW
    have h1 : W ≤ policyBellman M γ (greedy M γ W) W := by rwa [policyBellman_greedy]
    exact (le_policyValue_of_le_policyBellman hM hγ0 hγ1 _ h1).trans
      (policyValue_le_optimalValue hM hγ0 hγ1 _)
  -- The value-iteration iterates lie below.
  have hvi : ∀ j, valueIteration M γ j V₀ ≤ V j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
        rw [valueIteration, Function.iterate_succ_apply', ← valueIteration]
        exact (bellman_mono hM hγ0 ih).trans (hstep j)
  refine ⟨⟨(hle k).trans (hstep k), hle k⟩, ⟨hvi k, hopt _ (hle k)⟩, fun s => ⟨?_, ?_⟩⟩
  · exact sub_nonneg.2 (hopt _ (hle k) s)
  · -- The value-iteration rate is main's approximate value iteration bound with zero error.
    have h1 := dist_optimalValue_approximateValueIteration_le hM hγ0 hγ1
      (V := fun n => valueIteration M γ n V₀) (ε := 0) (fun n => by
        simp only [valueIteration, Function.iterate_succ_apply', dist_self, le_refl]) k
    simp only [zero_div, mul_zero, add_zero] at h1
    have h3 : |valueIteration M γ k V₀ s - optimalValue M γ hM hγ0 hγ1 s| ≤
        γ ^ k * dist (optimalValue M γ hM hγ0 hγ1) V₀ := by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact (dist_le_pi_dist _ _ s).trans h1
    have h2 := hvi k s
    rw [abs_le] at h3
    simp only [hV] at h2
    linarith [h3.1]

end Cslib.Algorithms.Lean.MarkovDecision
