/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BellmanResidualBound
public import CSLibExt.Algorithms.Lean.MDP.QBellman

/-!
# Action gaps and the loss of greedy policies

Let `Q̂` be within `ε` of the optimal action values `Q*` of a finite discounted Markov decision
process in every state-action pair, and `π` greedy for `Q̂`. In a state where every suboptimal
action is worse than the optimal value by more than `2 ε` (the *action gap* exceeds `2 ε`), `π`
acts optimally; in every state, its action loses at most `2 ε`. Through the discounted state
distribution of `π`, the loss `V* - V^π` is therefore at most `2 ε / (1 - γ)` times the discounted
time spent in states whose action gap is at most `2 ε`. If those states have weight at most
`c t^ζ` for `t = 2 ε` under a reference law that dominates the discounted state distribution,
the weighted loss is of order `ε^(1 + ζ)` instead of `ε`.

## Implementation notes

The action gap of a state `x` is the least positive value of `V*(x) - Q*(x, a)`; a state where
every action is optimal has no gap. The statements never name the gap: the states whose gap is at
most `t` are those with an action `a` such that `0 < V*(x) - Q*(x, a) ≤ t`. The greedy policy is
any `π` with `Q̂(s, b) ≤ Q̂(s, π s)` for every action `b`, whatever its choice among ties. The
discounted state distribution is `visitation`, `(1 - γ) ∑ₜ γᵗ (P^π)ᵗ`.

## References

* A. M. Farahmand, *Action-Gap Phenomenon in Reinforcement Learning*, Advances in Neural
  Information Processing Systems 24, 2011, Sections 2 and 3.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Simplex

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
  {γ : ℝ}

omit [DecidableEq S] in
-- Every optimal action value is at most the optimal value, and one attains it.
private theorem optimalQ_le_optimalValue (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s : S) :
    (∀ a, optimalQ M γ hM hγ0 hγ1 (s, a) ≤ optimalValue M γ hM hγ0 hγ1 s) ∧
      ∃ a, optimalQ M γ hM hγ0 hγ1 (s, a) = optimalValue M γ hM hγ0 hγ1 s := by
  have h := congrFun (qMax_optimalQ hM hγ0 hγ1) s
  simp only [qMax] at h
  refine ⟨fun a => h ▸ Finset.le_sup' (fun b => optimalQ M γ hM hγ0 hγ1 (s, b))
    (Finset.mem_univ a), ?_⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun b => optimalQ M γ hM hγ0 hγ1 (s, b))
  exact ⟨a, ha.symm.trans h⟩

omit [DecidableEq S] in
-- The action of a policy greedy for an `ε`-accurate estimate loses at most `2 ε`.
private theorem optimalValue_sub_optimalQ_greedy (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {Qh : S × A → ℝ} {ε : ℝ}
    (hQ : ∀ s a, |Qh (s, a) - optimalQ M γ hM hγ0 hγ1 (s, a)| ≤ ε) {π : S → A}
    (hπ : ∀ s b, Qh (s, b) ≤ Qh (s, π s)) (s : S) :
    0 ≤ optimalValue M γ hM hγ0 hγ1 s - optimalQ M γ hM hγ0 hγ1 (s, π s) ∧
      optimalValue M γ hM hγ0 hγ1 s - optimalQ M γ hM hγ0 hγ1 (s, π s) ≤ 2 * ε := by
  obtain ⟨hle, a, ha⟩ := optimalQ_le_optimalValue hM hγ0 hγ1 s
  have h1 := abs_le.1 (hQ s a)
  have h2 := abs_le.1 (hQ s (π s))
  have h3 := hπ s a
  exact ⟨sub_nonneg.2 (hle (π s)), by linarith⟩

-- The loss of a policy is the discounted average, under its state distribution, of the loss of
-- its actions against the optimal action values.
private theorem optimalValue_sub_policyValue_eq (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → A) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s =
      (∑ x, visitation (transitionMatrix_mem_rowStochastic hM π) hγ0 hγ1 s x *
        (optimalValue M γ hM hγ0 hγ1 x - optimalQ M γ hM hγ0 hγ1 (x, π x))) / (1 - γ) := by
  have h1γ : (1 - γ) ≠ 0 := by linarith
  set hP := transitionMatrix_mem_rowStochastic hM π
  have h := congrFun (policyValue_sub_eq_mrpValue_residual hM hγ0 hγ1 π
    (optimalValue M γ hM hγ0 hγ1)) s
  have h2 := sum_visitation_mul hP hγ0 hγ1
    (policyBellman M γ π (optimalValue M γ hM hγ0 hγ1) - optimalValue M γ hM hγ0 hγ1) s
  simp only [Pi.sub_apply] at h h2
  have hq : ∀ x, policyBellman M γ π (optimalValue M γ hM hγ0 hγ1) x =
      optimalQ M γ hM hγ0 hγ1 (x, π x) := fun x => (optimalQ_eq_qValue hM hγ0 hγ1 x (π x)).symm
  simp only [hq] at h2
  have e : ∑ x, visitation hP hγ0 hγ1 s x *
      (optimalValue M γ hM hγ0 hγ1 x - optimalQ M γ hM hγ0 hγ1 (x, π x)) =
      -∑ x, visitation hP hγ0 hγ1 s x *
        (optimalQ M γ hM hγ0 hγ1 (x, π x) - optimalValue M γ hM hγ0 hγ1 x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e, h2, ← h]
  field_simp
  ring

/-- **Small action gaps control the loss of a greedy policy.** Let $M$ be a Markov decision
process with finitely many states, a nonempty finite set of actions, real rewards $r(s, a)$ and
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$. Write $V^*$ for the optimal value, $Q^*(s, a) = r(s, a) + \gamma \sum_{s'}
P(s, a, s') V^*(s')$ for the optimal action values, and $V^\pi$ for the value of a deterministic
policy $\pi$. Let $\hat Q$ be a real function on state-action pairs and $\varepsilon$ a real
number with $|\hat Q(s, a) - Q^*(s, a)| \le \varepsilon$ for all $s, a$, and let $\pi$ be greedy for
$\hat Q$: $\hat Q(s, b) \le \hat Q(s, \pi(s))$ for all $s, b$. Say that the action gap of a state
$x$ is at most $t$ if some action $a$ has $0 < V^*(x) - Q^*(x, a) \le t$ (a state where every
action is optimal has no gap). Let $d(s, x) = (1 - \gamma) \sum_{k \ge 0} \gamma^k
(P^\pi)^k(s, x)$ be the discounted state distribution of $\pi$, with
$P^\pi(s, s') = P(s, \pi(s), s')$. Then:

1. in every state $s$, $0 \le V^*(s) - Q^*(s, \pi(s)) \le 2\varepsilon$, and if
   $Q^*(s, \pi(s)) < V^*(s)$, the action gap of $s$ is at most $2\varepsilon$;
2. in every state $s$,
   $$V^*(s) - V^\pi(s) \le \frac{2\varepsilon}{1 - \gamma} \sum_{x \in N} d(s, x)
   \quad\text{and}\quad \sum_{x \in N} d(s, x) \le \sum_{x \in G} d(s, x),$$
   where $N$ is the set of states $x$ with $Q^*(x, \pi(x)) < V^*(x)$ and $G$ the set of states
   whose action gap is at most $2\varepsilon$.

In particular, if no state has an action gap at most $2\varepsilon$, then $\pi$ is optimal.

Source: A. M. Farahmand, *Action-Gap Phenomenon in Reinforcement Learning*, Advances in Neural
Information Processing Systems 24, 2011, proof of Theorem 1, $L^\infty$ part, for two actions: item
1 is its first step, and item 2 combines it with the identity $V^* - V^\pi = \sum_{k \ge 0} \gamma^k
(P^\pi)^k \bigl(V^* - Q^*(\cdot, \pi(\cdot))\bigr)$ of the same proof. -/
theorem optimalValue_sub_policyValue_le_actionGap (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {Qh : S × A → ℝ} {ε : ℝ}
    (hQ : ∀ s a, |Qh (s, a) - optimalQ M γ hM hγ0 hγ1 (s, a)| ≤ ε) {π : S → A}
    (hπ : ∀ s b, Qh (s, b) ≤ Qh (s, π s)) :
    let Vs := optimalValue M γ hM hγ0 hγ1
    let Qs := optimalQ M γ hM hγ0 hγ1
    let d := visitation (transitionMatrix_mem_rowStochastic hM π) hγ0 hγ1
    let G := Finset.univ.filter fun x => ∃ a, 0 < Vs x - Qs (x, a) ∧ Vs x - Qs (x, a) ≤ 2 * ε
    let N := Finset.univ.filter fun x => Qs (x, π x) < Vs x
    (∀ s, 0 ≤ Vs s - Qs (s, π s) ∧ Vs s - Qs (s, π s) ≤ 2 * ε ∧
      (Qs (s, π s) < Vs s → s ∈ G)) ∧
    ∀ s, Vs s - policyValue M γ hM hγ0 hγ1 π s ≤ 2 * ε / (1 - γ) * ∑ x ∈ N, d s x ∧
      ∑ x ∈ N, d s x ≤ ∑ x ∈ G, d s x := by
  intro Vs Qs d G N
  have h1γ : 0 < 1 - γ := by linarith
  have hpt := optimalValue_sub_optimalQ_greedy hM hγ0 hγ1 hQ hπ
  have hNG : N ⊆ G := fun x hx => by
    simp only [N, G, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨π x, sub_pos.2 hx, (hpt x).2⟩
  refine ⟨fun s => ⟨(hpt s).1, (hpt s).2, fun hs => hNG (by simp [N, hs])⟩, fun s => ⟨?_, ?_⟩⟩
  · rw [optimalValue_sub_policyValue_eq hM hγ0 hγ1 π s, div_mul_eq_mul_div, mul_comm (2 * ε),
      Finset.sum_mul]
    refine div_le_div_of_nonneg_right ?_ h1γ.le
    calc ∑ x, d s x * (Vs x - Qs (x, π x)) = ∑ x ∈ N, d s x * (Vs x - Qs (x, π x)) := by
          refine (Finset.sum_subset (Finset.subset_univ N) fun x _ hx => ?_).symm
          simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
          have := (hpt x).1
          rw [show Vs x - Qs (x, π x) = 0 by linarith, mul_zero]
      _ ≤ ∑ x ∈ N, d s x * (2 * ε) := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hpt x).2 (visitation_nonneg _ hγ0 hγ1 s x)
  · exact Finset.sum_le_sum_of_subset_of_nonneg hNG fun x _ _ => visitation_nonneg _ hγ0 hγ1 s x

/-- **Fast rates for greedy policies under an action-gap condition.** Let $M$ be a Markov decision
process with finitely many states, a nonempty finite set of actions, real rewards $r(s, a)$ and
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$. Write $V^*$ for the optimal value, $Q^*(s, a) = r(s, a) + \gamma \sum_{s'}
P(s, a, s') V^*(s')$ for the optimal action values, and $V^\pi$ for the value of a deterministic
policy $\pi$. Let $\hat Q$ be a real function on state-action pairs and $\varepsilon$ a real
number with $|\hat Q(s, a) - Q^*(s, a)| \le \varepsilon$ for all $s, a$, and let $\pi$ be greedy for
$\hat Q$: $\hat Q(s, b) \le \hat Q(s, \pi(s))$ for all $s, b$. Let $G$ be the set of states $x$ with
an action $a$ such that $0 < V^*(x) - Q^*(x, a) \le 2\varepsilon$ (the states whose action gap is
at most $2\varepsilon$). Let $\nu \ge 0$ and $\rho$ be real functions on the states and $C$ a real
number with $(1 - \gamma) \sum_{k \ge 0} \gamma^k \bigl(\nu (P^\pi)^k\bigr)(x) \le C \rho(x)$ for
every state $x$, where $P^\pi(s, s') = P(s, \pi(s), s')$. Then:

1. $$\sum_s \nu(s) \bigl(V^*(s) - V^\pi(s)\bigr) \le \frac{2\varepsilon C}{1 - \gamma}
   \sum_{x \in G} \rho(x);$$
2. if $\varepsilon \ge 0$, $C \ge 0$, $\zeta \ge 0$ and $\sum_{x \in G} \rho(x) \le c
   (2\varepsilon)^\zeta$, as holds when the states whose action gap is at most $t$ have
   $\rho$-weight at most $c t^\zeta$ for every $t > 0$, then
   $$\sum_s \nu(s) \bigl(V^*(s) - V^\pi(s)\bigr) \le \frac{C c}{1 - \gamma}
   (2\varepsilon)^{1 + \zeta}.$$

Source: A. M. Farahmand, *Action-Gap Phenomenon in Reinforcement Learning*, Advances in Neural
Information Processing Systems 24, 2011, Theorem 1, the $L^\infty$ part, for two actions, a general
state space, the action-gap condition under the stationary distribution of an optimal policy and a
concentrability coefficient taken over all policies; here for any finite number of actions, with the
discounted state distribution of the greedy policy itself. -/
theorem sum_mul_optimalValue_sub_policyValue_le_actionGap (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {Qh : S × A → ℝ} {ε : ℝ}
    (hQ : ∀ s a, |Qh (s, a) - optimalQ M γ hM hγ0 hγ1 (s, a)| ≤ ε) {π : S → A}
    (hπ : ∀ s b, Qh (s, b) ≤ Qh (s, π s)) (ν ρ : S → ℝ) (C : ℝ) (hν : ∀ s, 0 ≤ ν s)
    (hC : ∀ x, ∑ s, ν s * visitation (transitionMatrix_mem_rowStochastic hM π) hγ0 hγ1 s x ≤
      C * ρ x) :
    let Vs := optimalValue M γ hM hγ0 hγ1
    let Qs := optimalQ M γ hM hγ0 hγ1
    let G := Finset.univ.filter fun x => ∃ a, 0 < Vs x - Qs (x, a) ∧ Vs x - Qs (x, a) ≤ 2 * ε
    ∑ s, ν s * (Vs s - policyValue M γ hM hγ0 hγ1 π s) ≤
        2 * ε * C / (1 - γ) * ∑ x ∈ G, ρ x ∧
      (0 ≤ ε → 0 ≤ C → ∀ c ζ : ℝ, 0 ≤ ζ → ∑ x ∈ G, ρ x ≤ c * (2 * ε) ^ ζ →
        ∑ s, ν s * (Vs s - policyValue M γ hM hγ0 hγ1 π s) ≤
          C * c / (1 - γ) * (2 * ε) ^ (1 + ζ)) := by
  intro Vs Qs G
  have h1γ : 0 < 1 - γ := by linarith
  set d := visitation (transitionMatrix_mem_rowStochastic hM π) hγ0 hγ1
  have hpt := optimalValue_sub_optimalQ_greedy hM hγ0 hγ1 hQ hπ
  -- the loss of the action of `π` vanishes outside `G`
  have hF : ∀ x, Vs x - Qs (x, π x) ≤ if x ∈ G then 2 * ε else 0 := fun x => by
    split_ifs with hx
    · exact (hpt x).2
    · have : ¬ Qs (x, π x) < Vs x := fun h => hx (by
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨π x, sub_pos.2 h, (hpt x).2⟩)
      linarith
  have hCρ : ∀ x, 0 ≤ C * ρ x := fun x => (Finset.sum_nonneg fun s _ =>
    mul_nonneg (hν s) (visitation_nonneg _ hγ0 hγ1 s x)).trans (hC x)
  have e : ∀ s, Vs s - policyValue M γ hM hγ0 hγ1 π s =
      (∑ x, d s x * (Vs x - Qs (x, π x))) / (1 - γ) := fun s =>
    optimalValue_sub_policyValue_eq hM hγ0 hγ1 π s
  have hmain : ∑ s, ν s * (Vs s - policyValue M γ hM hγ0 hγ1 π s) ≤
      2 * ε * C / (1 - γ) * ∑ x ∈ G, ρ x := by
    calc ∑ s, ν s * (Vs s - policyValue M γ hM hγ0 hγ1 π s)
        = (∑ x, (∑ s, ν s * d s x) * (Vs x - Qs (x, π x))) / (1 - γ) := by
          simp only [e, mul_div_assoc', ← Finset.sum_div]
          congr 1
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => by ring
      _ ≤ (∑ x, C * ρ x * (if x ∈ G then 2 * ε else 0)) / (1 - γ) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) h1γ.le
          calc (∑ s, ν s * d s x) * (Vs x - Qs (x, π x)) ≤ C * ρ x * (Vs x - Qs (x, π x)) :=
                mul_le_mul_of_nonneg_right (hC x) (hpt x).1
            _ ≤ _ := mul_le_mul_of_nonneg_left (hF x) (hCρ x)
      _ = 2 * ε * C / (1 - γ) * ∑ x ∈ G, ρ x := by
          simp only [mul_ite, mul_zero]
          rw [Finset.sum_ite_mem, Finset.univ_inter, div_mul_eq_mul_div, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun x _ => by ring
  refine ⟨hmain, fun hε hC0 c ζ hζ hG => ?_⟩
  have hk : 0 ≤ 2 * ε * C / (1 - γ) := div_nonneg (by positivity) h1γ.le
  calc _ ≤ 2 * ε * C / (1 - γ) * ∑ x ∈ G, ρ x := hmain
    _ ≤ 2 * ε * C / (1 - γ) * (c * (2 * ε) ^ ζ) := mul_le_mul_of_nonneg_left hG hk
    _ = C * c / (1 - γ) * (2 * ε * (2 * ε) ^ ζ) := by ring
    _ = C * c / (1 - γ) * (2 * ε) ^ (1 + ζ) := by
        rw [Real.rpow_add' (by positivity) (by linarith), Real.rpow_one]

end Cslib.Algorithms.Lean.MarkovDecision
