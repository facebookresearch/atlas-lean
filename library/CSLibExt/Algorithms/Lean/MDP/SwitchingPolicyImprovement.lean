/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PolicyIteration
public import CSLibExt.Algorithms.Lean.MDP.StochasticPolicy
import Mathlib.Analysis.Convex.Combination

/-!
# Policy improvement over policies that switch between modes

A policy with modes acts in a Markov decision process with an internal mode `i` from a finite set
`I`: in mode `i` it chooses its action with the stochastic policy `π_i`, and after a transition from
`s` by `a` to `y` it moves to mode `j` with probability `κ_i(j | s, a, y)`. Its action values
`Q_i(s, a)` solve the system `Q_i(s, a) = r(s, a) + γ ∑_y P(s, a, y) ∑_j κ_i(j | s, a, y) ∑_b π_j(b
| y) Q_j(y, b)`. Assume finite state and action sets, stochastic transitions and `0 ≤ γ < 1`.
Randomly switching policies, options and finite-state controllers motivate this model.

* `exists_unique_modeValues`: the system has exactly one solution.
* `modeSwitching_policyImprovement`: with nonempty action and mode sets, a deterministic policy
  greedy for `M(s, a) = max_i Q_i(s, a)` has action values at least `M` and is optimal if they equal
  `M`. For any family satisfying the system with `≤`, the state value dominates each average `∑_a
  π_i(a | s) Q_i(s, a)`; for the exact solution these are the mode values.

The tests give an example where omitting a reachable mode breaks the guarantee.

## References

* [S. Thakoor, M. Rowland, D. Borsa, W. Dabney, R. Munos and A. Barreto, *Generalised Policy
  Improvement with Geometric Policy Composition*, Proceedings of the 39th International Conference
  on Machine Learning, PMLR 162, 21272–21307, 2022][thakoor2022generalised], arXiv:2206.08736v1.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset

variable {S A I : Type*} [Fintype S] [Fintype A] [Fintype I]

-- The process on pairs of a state and a mode.
private def modeMDP (M : MDP S A ℝ) (κ : I → S → A → S → I → ℝ) : MDP (S × I) A ℝ where
  reward p a := M.reward p.1 a
  prob p a q := M.prob p.1 a q.1 * κ p.2 p.1 a q.1 q.2

omit [Fintype A] in
-- The action value on pairs, written as a sum over states and modes.
private lemma qValue_modeMDP (M : MDP S A ℝ) (κ : I → S → A → S → I → ℝ) (γ : ℝ)
    (V : S × I → ℝ) (s : S) (i : I) (a : A) :
    qValue (modeMDP M κ) γ V (s, i) a =
      M.reward s a + γ * ∑ y, M.prob s a y * ∑ j, κ i s a y j * V (y, j) := by
  simp only [qValue, modeMDP, Fintype.sum_prod_type, mul_sum, mul_assoc]

-- An average with probability weights of values at most `c` is at most `c`: Mathlib's bound of
-- a center of mass by the largest point.
private lemma sum_mul_le_of_le {X : Type*} [Fintype X] {p f : X → ℝ} {c : ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hf : ∀ x, f x ≤ c) : ∑ x, p x * f x ≤ c := by
  have h := centerMass_le_sup (s := univ) (f := f) (fun x _ => hp0 x) (by rw [hp1]; exact one_pos)
  rw [centerMass_eq_of_sum_1 _ _ hp1] at h
  simp only [smul_eq_mul] at h
  exact h.trans (sup'_le _ _ fun x _ => hf x)

/-- **Unique mode action values in a finite stochastic decision process with stochastic mode
policies and transitions and $0 \le \gamma < 1$.** Let a Markov decision process have finite sets of
states $S$ and actions $A$, rewards $r(s,a)$, transition probabilities $P(s,a,y) \ge 0$ with $\sum_y
P(s,a,y) = 1$, and let $0 \le \gamma < 1$. Let $I$ be a finite set of modes; for each mode $i$ let
$\pi_i(a \mid s) \ge 0$ with $\sum_a \pi_i(a \mid s) = 1$, and let $\kappa_i(j \mid s, a, y) \ge 0$
with $\sum_j \kappa_i(j \mid s, a, y) = 1$. Then there is exactly one family of functions $Q_i(s,
a)$ such that for all $i$, $s$ and $a$ $$Q_i(s,a) = r(s,a) + \gamma \sum_{y} P(s,a,y) \sum_{j}
\kappa_i(j \mid s,a,y) \sum_{b} \pi_j(b \mid y)\, Q_j(y,b).$$

Source: [S. Thakoor et al., *Generalised Policy Improvement with Geometric Policy Composition*, ICML
2022][thakoor2022generalised], Section 4, the Bellman equation after Theorem 4.2, and Appendix B.4,
give the equation for successive policies with a fixed switching probability. Derived here:
existence and uniqueness for arbitrary stochastic transitions on finitely many modes. -/
theorem exists_unique_modeValues {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (π : I → S → A → ℝ) (hπ : ∀ i, IsRowStochastic (π i))
    (κ : I → S → A → S → I → ℝ) (hκ0 : ∀ i s a y j, 0 ≤ κ i s a y j)
    (hκ1 : ∀ i s a y, ∑ j, κ i s a y j = 1) :
    ∃! Q : I → S × A → ℝ, ∀ i s a, Q i (s, a) =
      M.reward s a + γ * ∑ y, M.prob s a y * ∑ j, κ i s a y j * ∑ b, π j y b * Q j (y, b) := by
  have hM' : (modeMDP M κ).Stochastic := by
    refine ⟨fun p a q => mul_nonneg (hM.1 _ _ _) (hκ0 _ _ _ _ _), fun p a => ?_⟩
    simp only [modeMDP, Fintype.sum_prod_type, ← mul_sum, hκ1, mul_one, hM.2]
  have hπ' : IsRowStochastic fun (p : S × I) a => π p.2 p.1 a :=
    ⟨fun p a => (hπ p.2).1 p.1 a, fun p => (hπ p.2).2 p.1⟩
  set V := stochPolicyValue (modeMDP M κ) γ hM' hγ0 hγ1 _ hπ'
  -- the values of modes are the averages of their action values
  have hV : ∀ y j, V (y, j) = ∑ b, π j y b * qValue (modeMDP M κ) γ V (y, j) b := fun y j =>
    stochPolicyValue_eq hM' hγ0 hγ1 hπ' (y, j)
  refine ⟨fun i p => qValue (modeMDP M κ) γ V (p.1, i) p.2, fun i s a => ?_, fun Q hQ => ?_⟩
  · simp only [qValue_modeMDP]
    simp only [← qValue_modeMDP, ← hV]
  · set W : S × I → ℝ := fun p => ∑ b, π p.2 p.1 b * Q p.2 (p.1, b)
    have hQW : ∀ i s a, Q i (s, a) = qValue (modeMDP M κ) γ W (s, i) a := fun i s a => by
      rw [hQ i s a, qValue_modeMDP]
    have hWV : W = V := eq_stochPolicyValue hM' hγ0 hγ1 hπ' fun p => by
      simp only [W, ← hQW]
    funext i p
    rw [hQW, hWV]

/-- **Greedy policy bounds for a finite nonempty set of modes under the discounted Bellman
inequality.** Let a Markov decision process have finite sets of states $S$ and actions $A$, with $A$
nonempty, rewards $r(s,a)$, transition probabilities $P(s,a,y) \ge 0$ with $\sum_y P(s,a,y) = 1$,
and let $0 \le \gamma < 1$. For a map $\sigma$ from states to actions, let $V^{\sigma}$ be its
value, the solution of $V^{\sigma}(s) = r(s,\sigma(s)) + \gamma \sum_y P(s,\sigma(s),y)\,
V^{\sigma}(y)$, let $Q^{\sigma}(s,a) = r(s,a) + \gamma \sum_y P(s,a,y)\, V^{\sigma}(y)$, and let
$V^*$ be the optimal value. Let $I$ be a finite nonempty set of modes; for each mode $i$ let
$\pi_i(a \mid s) \ge 0$ with $\sum_a \pi_i(a \mid s) = 1$, and let $\kappa_i(j \mid s, a, y) \ge 0$
with $\sum_j \kappa_i(j \mid s, a, y) = 1$. Let $Q_i(s,a)$ be real numbers such that for all $i$,
$s$ and $a$ $$Q_i(s,a) \le r(s,a) + \gamma \sum_{y} P(s,a,y) \sum_{j} \kappa_i(j \mid s,a,y)
\sum_{b} \pi_j(b \mid y)\, Q_j(y,b).$$ Let $M(s,a) = \max_i Q_i(s,a)$, and let $\sigma$ be a map
from states to actions with $M(s,a) \le M(s,\sigma(s))$ for all $s$ and $a$. Then:

1. $Q_i(s,a) \le Q^{\sigma}(s,a)$ for all $i$, $s$ and $a$;
2. $\sum_a \pi_i(a \mid s)\, Q_i(s,a) \le V^{\sigma}(s)$ for all $i$ and $s$;
3. if $Q^{\sigma}(s,a) = M(s,a)$ for all $s$ and $a$, then $V^{\sigma} = V^*$.

Source: for exact action values of a suffix-closed collection of geometrically switching policies,
items 1 and 3 follow the deterministic greedy case of [S. Thakoor et al., *Generalised Policy
Improvement with Geometric Policy Composition*, ICML 2022][thakoor2022generalised], Theorem 4.2 and
Appendix B.4. With exact values and no switching, item 1 is generalized policy improvement, their
Proposition 2.1, after A. Barreto et al., *Successor Features for Transfer in Reinforcement
Learning*, NeurIPS 2017 (not read; unverified). Derived here: arbitrary stochastic mode transitions,
the extension to the Bellman inequality and the explicit average bound in item 2. -/
theorem modeSwitching_policyImprovement [Nonempty A] [Nonempty I] {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : I → S → A → ℝ)
    (hπ : ∀ i, IsRowStochastic (π i)) (κ : I → S → A → S → I → ℝ)
    (hκ0 : ∀ i s a y j, 0 ≤ κ i s a y j) (hκ1 : ∀ i s a y, ∑ j, κ i s a y j = 1)
    (Q : I → S × A → ℝ) (hQ : ∀ i s a, Q i (s, a) ≤
      M.reward s a + γ * ∑ y, M.prob s a y * ∑ j, κ i s a y j * ∑ b, π j y b * Q j (y, b))
    (σ : S → A) (hσ : ∀ s a, univ.sup' univ_nonempty (fun i => Q i (s, a)) ≤
      univ.sup' univ_nonempty (fun i => Q i (s, σ s))) :
    (∀ i s a, Q i (s, a) ≤ qValue M γ (policyValue M γ hM hγ0 hγ1 σ) s a) ∧
    (∀ i s, ∑ a, π i s a * Q i (s, a) ≤ policyValue M γ hM hγ0 hγ1 σ s) ∧
    ((∀ s a, qValue M γ (policyValue M γ hM hγ0 hγ1 σ) s a =
        univ.sup' univ_nonempty (fun i => Q i (s, a))) →
      policyValue M γ hM hγ0 hγ1 σ = optimalValue M γ hM hγ0 hγ1) := by
  set W : S × A → ℝ := fun p => univ.sup' univ_nonempty fun i => Q i p
  set w : S → ℝ := fun s => W (s, σ s)
  have hle : ∀ i s a, Q i (s, a) ≤ w s := fun i s a =>
    (le_sup' (fun i => Q i (s, a)) (mem_univ i)).trans (hσ s a)
  have hQq : ∀ i s a, Q i (s, a) ≤ qValue M γ w s a := by
    intro i s a
    refine (hQ i s a).trans ?_
    rw [qValue]
    gcongr with y
    · exact hM.1 s a y
    refine sum_mul_le_of_le (hκ0 i s a y) (hκ1 i s a y) fun j => ?_
    exact sum_mul_le_of_le ((hπ j).1 y) ((hπ j).2 y) fun b => hle j y b
  have hw : w ≤ policyBellman M γ σ w := fun s =>
    sup'_le _ _ fun i _ => hQq i s (σ s)
  have hwV := le_policyValue_of_le_policyBellman hM hγ0 hγ1 σ hw
  refine ⟨fun i s a => (hQq i s a).trans (qValue_mono hM hγ0 hwV s a),
    fun i s => (sum_mul_le_of_le ((hπ i).1 s) ((hπ i).2 s) fun a => hle i s a).trans (hwV s),
    fun heq => eq_optimalValue_of_bellman_eq hM hγ0 hγ1 ?_⟩
  funext s
  have hfix := congrFun (policyBellman_policyValue hM hγ0 hγ1 σ) s
  rw [policyBellman, heq] at hfix
  rw [bellman, ← hfix]
  refine le_antisymm (sup'_le _ _ fun a _ => ?_) ?_
  · rw [heq]
    exact hσ s a
  · rw [← heq s (σ s)]
    exact le_sup' _ (mem_univ (σ s))

end Cslib.Algorithms.Lean.MarkovDecision
