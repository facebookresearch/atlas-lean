/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BellmanResidualBound
public import CSLibExt.Algorithms.Lean.MDP.DiscountedLP

/-!
# Approximate linear programming

For a finite stochastic Markov decision process with nonempty action set and `0 ≤ γ < 1`, the
optimal value `V*` is the least function `V` with `T V ≤ V`, where `T` is the Bellman optimality
operator. The approximate linear program restricts this to a set `U` of functions (a subspace in
applications): minimise `∑ s, c(s) V(s)` over `V ∈ U` with `T V ≤ V`, for state weights `c ≥ 0`.
Since every feasible `V` lies above `V*`, the program minimises the `c`-weighted distance to `V*`.
If `U` contains a function `u` within `ε ξ` of `V*` and the shift `u + k ξ`, where `ξ > 0` satisfies
`γ ∑ y, p(s, a, y) ξ(y) ≤ β ξ(s)` with `β < 1` and `k = (1 + β) ε / (1 - β)`, then `u + k ξ` is
feasible and every solution is within `2 ε / (1 - β) ∑ s, c(s) ξ(s)` of `V*` in that distance. A
policy greedy for a function `J ≥ V*` loses, in every state `s`, at most `1 / (1 - γ)` times the
average of `J - V*` under the discounted state distribution of the policy from `s`, minus `(J -
V*)(s)`.

## Implementation notes

`U` is any set of functions. The weights `ξ` play the role of a Lyapunov function. The program
is not solved here: a solution is any feasible `V` whose objective is at most that of every
feasible element of `U`.

## References

* D. P. de Farias and B. Van Roy, *The Linear Programming Approach to Approximate Dynamic
  Programming*, Operations Research 51(6), 850–865, 2003; the theorem numbers are those of the
  version on the second author's web page.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Simplex

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
  {γ : ℝ}

-- A function above its Bellman image lies above the optimal value.
omit [DecidableEq S] in
private theorem optimalValue_le_of_bellman_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {V : S → ℝ} (hV : bellman M γ V ≤ V) : optimalValue M γ hM hγ0 hγ1 ≤ V :=
  (DiscountedLP.isLeast_primalFeasible hM hγ0 hγ1).2 fun s a =>
    (Finset.le_sup' (qValue M γ V s) (Finset.mem_univ a)).trans (hV s)

omit [DecidableEq S] in
/-- **The error of the approximate linear program.** Let $M$ be a Markov decision process with
finitely many states, a nonempty finite set of actions, real rewards $r(s, a)$ and transition
probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$. Let $T$ be the Bellman optimality operator,
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')\bigr)$, and $V^*$ the optimal
value. Let $U$ be a set of real functions on the states and $c \ge 0$ a real function on the
states. Then:

1. if $TV \le V$, then
   $\sum_s c(s) |V(s) - V^*(s)| = \sum_s c(s) V(s) - \sum_s c(s) V^*(s)$, since $V^* \le V$;
2. let $\xi > 0$ be a real function on the states and $\beta < 1$ a real number with
   $\gamma \sum_y P(s, a, y) \xi(y) \le \beta \xi(s)$ for all $s$ and $a$, let $\varepsilon$ be a
   real number and $u \in U$ with $|V^*(s) - u(s)| \le \varepsilon \xi(s)$ for every state $s$,
   let $k = (1 + \beta) \varepsilon / (1 - \beta)$, and suppose $u + k\xi \in U$. Then
   $T(u + k\xi) \le u + k\xi$, and every $\tilde V$ with $T\tilde V \le \tilde V$ and
   $\sum_s c(s) \tilde V(s) \le \sum_s c(s) W(s)$ for every $W \in U$ with $TW \le W$ satisfies
   $$\sum_s c(s) |\tilde V(s) - V^*(s)| \le \frac{2\varepsilon}{1 - \beta} \sum_s c(s) \xi(s).$$

Inequalities between functions hold in every state.

Source: D. P. de Farias and B. Van Roy, *The Linear Programming Approach to Approximate Dynamic
Programming*, Operations Research 51(6), 850–865, 2003, in cost form for a span of basis functions:
item 1 is in the proof of Lemma 3.1; for item 2, Definition 4.1 gives the Lyapunov condition, Lemma
4.3 the feasible shift and Theorem 4.2 the bound. The case $\xi=1$, $\beta=\gamma$ is Theorem 4.1.
Derived here: the formulation for arbitrary sets containing the approximant and its shift, with a
feasible comparator that need not belong to the set. -/
theorem approximateLinearProgram_spec (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (U : Set (S → ℝ)) (c : S → ℝ) (hc : ∀ s, 0 ≤ c s) :
    (∀ V : S → ℝ, bellman M γ V ≤ V →
      ∑ s, c s * |V s - optimalValue M γ hM hγ0 hγ1 s| =
        ∑ s, c s * V s - ∑ s, c s * optimalValue M γ hM hγ0 hγ1 s) ∧
    ∀ (ξ : S → ℝ) (β ε : ℝ), (∀ s, 0 < ξ s) → β < 1 →
      (∀ s a, γ * ∑ y, M.prob s a y * ξ y ≤ β * ξ s) →
      ∀ u ∈ U, (∀ s, |optimalValue M γ hM hγ0 hγ1 s - u s| ≤ ε * ξ s) →
      (fun s => u s + (1 + β) * ε / (1 - β) * ξ s) ∈ U →
      bellman M γ (fun s => u s + (1 + β) * ε / (1 - β) * ξ s) ≤
          (fun s => u s + (1 + β) * ε / (1 - β) * ξ s) ∧
        ∀ Vt : S → ℝ, bellman M γ Vt ≤ Vt →
          (∀ W ∈ U, bellman M γ W ≤ W → ∑ s, c s * Vt s ≤ ∑ s, c s * W s) →
          ∑ s, c s * |Vt s - optimalValue M γ hM hγ0 hγ1 s| ≤
            2 * ε / (1 - β) * ∑ s, c s * ξ s := by
  set Vs := optimalValue M γ hM hγ0 hγ1
  have item1 : ∀ V : S → ℝ, bellman M γ V ≤ V →
      ∑ s, c s * |V s - Vs s| = ∑ s, c s * V s - ∑ s, c s * Vs s := by
    intro V hV
    have hle := optimalValue_le_of_bellman_le hM hγ0 hγ1 hV
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by
      rw [abs_of_nonneg (sub_nonneg.2 (hle s))]; ring
  refine ⟨item1, fun ξ β ε hξ hβ hlyap u hu hε hk => ?_⟩
  have h1β : 0 < 1 - β := by linarith
  set k := (1 + β) * ε / (1 - β) with hkdef
  -- signs: `β ≥ 0` and `ε ≥ 0`, read off at any state
  have hβ0 : ∀ s, 0 ≤ β := fun s => by
    have h := hlyap s (Classical.arbitrary A)
    have h0 : 0 ≤ γ * ∑ y, M.prob s (Classical.arbitrary A) y * ξ y :=
      mul_nonneg hγ0 (Finset.sum_nonneg fun y _ =>
        mul_nonneg (hM.1 _ _ y) (hξ y).le)
    nlinarith [hξ s]
  have hε0 : ∀ s, 0 ≤ ε := fun s => by nlinarith [abs_nonneg (Vs s - u s), hε s, hξ s]
  have hk0 : ∀ s, 0 ≤ k := fun s =>
    div_nonneg (mul_nonneg (by linarith [hβ0 s]) (hε0 s)) h1β.le
  have hkε : k * (1 - β) = (1 + β) * ε := by
    rw [hkdef]; field_simp
  have hTV : bellman M γ Vs = Vs := bellman_optimalValue hM hγ0 hγ1
  -- feasibility of the shifted function
  have hfeas : bellman M γ (fun s => u s + k * ξ s) ≤ fun s => u s + k * ξ s := by
    intro s
    refine Finset.sup'_le _ _ fun a _ => ?_
    have e1 : qValue M γ (fun s => u s + k * ξ s) s a =
        qValue M γ Vs s a + γ * ∑ y, M.prob s a y * (u y - Vs y) +
          k * (γ * ∑ y, M.prob s a y * ξ y) := by
      simp only [qValue, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum]
      rw [← sub_eq_zero]
      ring_nf
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun y _ => by ring
    have h2 : qValue M γ Vs s a ≤ Vs s :=
      (Finset.le_sup' (qValue M γ Vs s) (Finset.mem_univ a)).trans_eq (congrFun hTV s)
    have h3 : γ * ∑ y, M.prob s a y * (u y - Vs y) ≤ ε * (γ * ∑ y, M.prob s a y * ξ y) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have h := (abs_le.1 (hε y)).1
      have h' : u y - Vs y ≤ ε * ξ y := by linarith
      calc γ * (M.prob s a y * (u y - Vs y)) ≤ γ * (M.prob s a y * (ε * ξ y)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h' (hM.1 s a y)) hγ0
        _ = ε * (γ * (M.prob s a y * ξ y)) := by ring
    have h4 := mul_le_mul_of_nonneg_left (hlyap s a) (hε0 s)
    have h5 := mul_le_mul_of_nonneg_left (hlyap s a) (hk0 s)
    have h6 := (abs_le.1 (hε s)).2
    have hkξ : k * ξ s = k * (β * ξ s) + ε * ξ s + ε * (β * ξ s) := by
      linear_combination ξ s * hkε
    change qValue M γ (fun s => u s + k * ξ s) s a ≤ u s + k * ξ s
    rw [e1]
    linarith
  refine ⟨hfeas, fun Vt hVt hmin => ?_⟩
  have hobj := hmin _ hk hfeas
  rw [item1 Vt hVt]
  have hsum : ∑ s, c s * (u s + k * ξ s) - ∑ s, c s * Vs s ≤ 2 * ε / (1 - β) * ∑ s, c s * ξ s := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have h6 := (abs_le.1 (hε s)).1
    have hek : ε + k = 2 * ε / (1 - β) := by
      rw [hkdef]; field_simp; ring
    have : u s + k * ξ s - Vs s ≤ (ε + k) * ξ s := by linarith
    rw [← hek]
    calc c s * (u s + k * ξ s) - c s * Vs s = c s * (u s + k * ξ s - Vs s) := by ring
      _ ≤ c s * ((ε + k) * ξ s) := mul_le_mul_of_nonneg_left this (hc s)
      _ = (ε + k) * (c s * ξ s) := by ring
  linarith

/-- **The policy of an upper bound on the optimal value.** Let $M$ be a Markov decision process
with finitely many states, a nonempty finite set of actions, real rewards $r(s, a)$ and transition
probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$. Let $V^*$ be the optimal value, $J$ a real function on the states with
$V^* \le J$, and $\pi$ a deterministic policy greedy for $J$: $\pi(s)$ maximizes
$r(s, a) + \gamma \sum_{s'} P(s, a, s') J(s')$ for every state $s$. Let $V^\pi$ be the value of
$\pi$ and $d(s, x) = (1 - \gamma) \sum_{t \ge 0} \gamma^t (P^\pi)^t(s, x)$ its discounted state
distribution, where $P^\pi(s, s') = P(s, \pi(s), s')$. Then:

1. in every state $s$,
   $$V^*(s) - V^\pi(s) \le \frac{1}{1 - \gamma} \sum_x d(s, x) \bigl(J(x) - V^*(x)\bigr) -
   \bigl(J(s) - V^*(s)\bigr);$$
2. for every real function $\nu \ge 0$ on the states,
   $$\sum_s \nu(s) \bigl(V^*(s) - V^\pi(s)\bigr) \le \frac{1}{1 - \gamma} \sum_x \Bigl(\sum_s
   \nu(s) d(s, x)\Bigr) \bigl(J(x) - V^*(x)\bigr) - \sum_s \nu(s) \bigl(J(s) - V^*(s)\bigr);$$
3. for real functions $\nu \ge 0$ and $c$ on the states with
   $\sum_s \nu(s) d(s, x) \le c(x)$ for every state $x$,
   $$\sum_s \nu(s) \bigl(V^*(s) - V^\pi(s)\bigr) \le \frac{1}{1 - \gamma} \sum_x c(x)
   \bigl(J(x) - V^*(x)\bigr).$$

Source: D. P. de Farias and B. Van Roy, *The Linear Programming Approach to Approximate Dynamic
Programming*, Operations Research 51(6), 850–865, 2003, Theorem 3.1, in cost form: the
bound of item 2 without its last term, for a probability vector $\nu$ and $J$ with $J \le TJ$;
here derived for every $J \ge V^*$, with the term $-(J(s) - V^*(s))$ kept. -/
theorem optimalValue_sub_policyValue_le_of_optimalValue_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {J : S → ℝ} (hJ : optimalValue M γ hM hγ0 hγ1 ≤ J) {π : S → A}
    (hπ : policyBellman M γ π J = bellman M γ J) :
    let Vs := optimalValue M γ hM hγ0 hγ1
    let Vp := policyValue M γ hM hγ0 hγ1 π
    let d := visitation (transitionMatrix_mem_rowStochastic hM π) hγ0 hγ1
    (∀ s, Vs s - Vp s ≤ (∑ x, d s x * (J x - Vs x)) / (1 - γ) - (J s - Vs s)) ∧
    (∀ ν : S → ℝ, (∀ s, 0 ≤ ν s) → ∑ s, ν s * (Vs s - Vp s) ≤
      (∑ x, (∑ s, ν s * d s x) * (J x - Vs x)) / (1 - γ) - ∑ s, ν s * (J s - Vs s)) ∧
    ∀ ν c : S → ℝ, (∀ s, 0 ≤ ν s) → (∀ x, ∑ s, ν s * d s x ≤ c x) →
      ∑ s, ν s * (Vs s - Vp s) ≤ (∑ x, c x * (J x - Vs x)) / (1 - γ) := by
  intro Vs Vp d
  have h1γ : 0 < 1 - γ := by linarith
  set hP := transitionMatrix_mem_rowStochastic hM π
  have hTJ : Vs ≤ bellman M γ J := by
    have h := bellman_mono hM hγ0 hJ
    rwa [bellman_optimalValue hM hγ0 hγ1] at h
  have hpt : ∀ s, Vs s - Vp s ≤ (∑ x, d s x * (J x - Vs x)) / (1 - γ) - (J s - Vs s) := by
    intro s
    have h := congrFun (policyValue_sub_eq_mrpValue_residual hM hγ0 hγ1 π J) s
    have h2 := sum_visitation_mul hP hγ0 hγ1 (policyBellman M γ π J - J) s
    simp only [Pi.sub_apply, hπ] at h h2
    have hres : Vp s - J s = (∑ x, d s x * (bellman M γ J x - J x)) / (1 - γ) := by
      rw [h, h2]; field_simp
    have hle : ∑ x, d s x * (J x - bellman M γ J x) ≤ ∑ x, d s x * (J x - Vs x) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by linarith [hTJ x])
        (visitation_nonneg hP hγ0 hγ1 s x)
    have hneg : ∑ x, d s x * (bellman M γ J x - J x) = -∑ x, d s x * (J x - bellman M γ J x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hdiv : (∑ x, d s x * (J x - bellman M γ J x)) / (1 - γ) ≤
        (∑ x, d s x * (J x - Vs x)) / (1 - γ) := div_le_div_of_nonneg_right hle h1γ.le
    rw [hneg, neg_div] at hres
    linarith
  have hν : ∀ ν : S → ℝ, (∀ s, 0 ≤ ν s) → ∑ s, ν s * (Vs s - Vp s) ≤
      (∑ x, (∑ s, ν s * d s x) * (J x - Vs x)) / (1 - γ) - ∑ s, ν s * (J s - Vs s) := by
    intro ν hν0
    calc ∑ s, ν s * (Vs s - Vp s)
        ≤ ∑ s, ν s * ((∑ x, d s x * (J x - Vs x)) / (1 - γ) - (J s - Vs s)) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) (hν0 s)
      _ = (∑ s, ν s * ∑ x, d s x * (J x - Vs x)) / (1 - γ) - ∑ s, ν s * (J s - Vs s) := by
          rw [Finset.sum_div, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ = _ := by
          congr 2
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => by ring
  refine ⟨hpt, hν, fun ν c hν0 hc => ?_⟩
  have h := hν ν hν0
  have h0 : 0 ≤ ∑ s, ν s * (J s - Vs s) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hν0 s) (sub_nonneg.2 (hJ s))
  have h1 : ∑ x, (∑ s, ν s * d s x) * (J x - Vs x) ≤ ∑ x, c x * (J x - Vs x) :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hc x) (sub_nonneg.2 (hJ x))
  have h2 := div_le_div_of_nonneg_right h1 h1γ.le
  linarith

end Cslib.Algorithms.Lean.MarkovDecision
