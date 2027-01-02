/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.BellmanResidualBound

/-!
# Policy iteration as Newton's method, and a quadratic error bound

For a finite discounted Markov decision process with `0 ≤ γ < 1`, a function `W` on the states and a
policy `π` greedy for `W` (`T_π W = T W`), the value of `π` is `V^π = W + (I - γ P^π)⁻¹ (T W - W)`
(`policyValue_sub_eq_mrpValue_residual`). The map `U ↦ T U - U` satisfies `T U - U ≥ (T W - W) -
(I - γ P^π) (U - W)` for every `U`: `-(I - γ P^π)` is a subgradient of this map at `W`, and
evaluating the greedy policy is one Newton step for the equation `T U - U = 0`. This equivalence of
policy iteration with Newton's method, the subgradient inequality and a quadratic bound under a
Lipschitz condition on the transition rows of greedy policies are due to Puterman and Brumelle
(1979).

* `policyIteration_newton_step`: the subgradient inequality, the error after one step `(I - γ P^π)
  (V* - V^π) ≤ γ (P^{π*} - P^π) (V* - W)` for every optimal `π*`, the bound `‖V* - V^π‖∞ ≤ 2 γ κ /
  (1 - γ) ‖V* - W - c‖∞` for every real `c` when the rows of `P^{π*}` and `P^π` are within `κ` in
  total variation, and the quadratic bound `‖V* - V^π‖∞ ≤ γ K / (1 - γ) ‖V* - W‖∞²` when the `ℓ¹`
  distance between these rows is at most `K ‖V* - W‖∞` in every state.
* `policyIteration_quadratic`: if `Δ > 0` is at most every positive gap `V*(s) - Q*(s, a)`, one
  step of policy iteration from `π` gives `‖V* - V^{π'}‖∞ ≤ (γ² / Δ) ‖V* - V^π‖∞²`, and `π'` is
  optimal as soon as `γ ‖V* - V^π‖∞ < Δ`.

## References

* M. L. Puterman and S. L. Brumelle, *On the convergence of policy iteration in stationary dynamic
  programming*, Mathematics of Operations Research 4(1), 60–69, 1979 (not read; unverified).
* M. S. Santos and J. Rust, *Convergence properties of policy iteration*, SIAM Journal on Control
  and Optimization 42(6), 2004, around equations (2.12) and (4.11) (not read; unverified).
* R. Munos, *Performance bounds in $L_p$-norm for approximate value iteration*, SIAM Journal on
  Control and Optimization 46(2), 541–561, 2007, equation (2.3) (not read; unverified).
* S. P. Singh and R. C. Yee, *An upper bound on the loss from approximate optimal-value functions*,
  Machine Learning 16, 1994 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset Matrix Simplex

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
  {γ : ℝ}

-- The distance of a difference to `0` is the distance.
omit [DecidableEq S] [Fintype A] [Nonempty A] in
private lemma dist_sub_zero (U V : S → ℝ) :
    dist (fun s ↦ U s - V s) (fun _ ↦ (0 : ℝ)) = dist U V := by
  apply le_antisymm
  · refine (dist_pi_le_iff dist_nonneg).2 fun s ↦ ?_
    rw [Real.dist_eq, sub_zero, ← Real.dist_eq]
    exact dist_le_pi_dist U V s
  · refine (dist_pi_le_iff dist_nonneg).2 fun s ↦ ?_
    have h := dist_le_pi_dist (fun s ↦ U s - V s) (fun _ ↦ (0 : ℝ)) s
    rw [Real.dist_eq, sub_zero] at h
    rw [Real.dist_eq]
    exact h

/-- **On a finite process with $0 \le \gamma < 1$, for a policy $\pi$ greedy for a function $W$,
$-(I - \gamma P^\pi)$ is a subgradient of $U \mapsto T U - U$ at $W$, and the error $V^* - V^\pi$ is
bounded through $V^* - W$.** Let $M$ be a Markov decision process with finitely many states, a
finite nonempty set of actions, real rewards $r(s, a)$ and transition probabilities $p(s, a, y)$
that are nonnegative and sum to $1$ over $y$, and let $0 \le \gamma < 1$. For a map $\sigma$ from
states to actions let $P^\sigma(s, y) = p(s, \sigma(s), y)$, $T_\sigma V(s) = r(s, \sigma(s)) +
\gamma \sum_y P^\sigma(s, y) V(y)$ and $T V(s) = \max_a \big( r(s, a) + \gamma \sum_y p(s, a, y)
V(y) \big)$; let $V^*$ be the optimal value ($T V^* = V^*$), $V^\sigma$ the value of $\sigma$
($T_\sigma V^\sigma = V^\sigma$), $(I - \gamma P^\sigma)^{-1} g$ the unique solution $x$ of $x = g +
\gamma P^\sigma x$, and $\|V\|_\infty = \max_s |V(s)|$. Maxima of absolute values over an empty
state space are taken to be zero. Let $W$ be a function on the states and $\pi$ a map with $T_\pi
W = T W$. Then:

1. for every function $U$ on the states and every state $s$, $T U(s) - U(s)$ is at least
   $T W(s) - W(s) - \big( (U - W)(s) - \gamma \sum_y P^\pi(s, y) (U - W)(y) \big)$, that is,
   $-(I - \gamma P^\pi)$ is a subgradient of $U \mapsto T U - U$ at $W$;

and for every $\pi^*$ with $V^{\pi^*} = V^*$, writing $D = V^* - V^\pi$ and
$g(s) = \gamma \sum_y \big( P^{\pi^*}(s, y) - P^\pi(s, y) \big) \big( V^*(y) - W(y) \big)$:

2. $D(s) - \gamma \sum_y P^\pi(s, y) D(y) \le g(s)$ for every state $s$;
3. $0 \le D \le (I - \gamma P^\pi)^{-1} g$ in every state;
4. for all reals $\kappa$ and $c$ with
   $\frac12 \sum_y |P^{\pi^*}(s, y) - P^\pi(s, y)| \le \kappa$ for every state $s$:
   $\|V^* - V^\pi\|_\infty \le \frac{2 \gamma \kappa}{1 - \gamma} \max_s |V^*(s) - W(s) - c|$;
5. for every real $K$ with
   $\sum_y |P^{\pi^*}(s, y) - P^\pi(s, y)| \le K \|V^* - W\|_\infty$ for every state $s$:
   $\|V^* - V^\pi\|_\infty \le \frac{\gamma K}{1 - \gamma} \|V^* - W\|_\infty^2$.

Source: items 1 and 5 are known: in M. L. Puterman and S. L. Brumelle, *On the convergence of policy
iteration in stationary dynamic programming*, Mathematics of Operations Research 4(1), 60–69, 1979
(not read; unverified), in an abstract setting, evaluating a greedy policy is a Newton step, with
the support inequality of item 1, and the bound of item 5 holds under a Lipschitz bound on the
transition rows of greedy policies; this attribution is stated in M. S. Santos and J. Rust,
*Convergence properties of policy iteration*, SIAM Journal on Control and Optimization 42(6), 2004,
around equations (2.12) and (4.11) (not read; unverified). Item 4 with $\kappa = 1$ and $c = 0$ (the
hypothesis then always holds) is R. Munos, *Performance bounds in $L_p$-norm for approximate value
iteration*, SIAM Journal on Control and Optimization 46(2), 541–561, 2007, equation (2.3) (not read;
unverified), and the bound of S. P. Singh and R. C. Yee, *An upper bound on the loss from
approximate optimal-value functions*, Machine Learning 16, 1994 (not read; unverified). Derived
here: items 2 and 3 and item 4 for other $\kappa$ and $c$. -/
theorem policyIteration_newton_step (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (W : S → ℝ) (π : S → A) (hgreedy : policyBellman M γ π W = bellman M γ W) :
    (∀ (U : S → ℝ) s, bellman M γ W s - W s -
        ((U s - W s) - γ * ∑ y, M.prob s (π s) y * (U y - W y)) ≤ bellman M γ U s - U s) ∧
    ∀ πstar : S → A, policyValue M γ hM hγ0 hγ1 πstar = optimalValue M γ hM hγ0 hγ1 →
      let D : S → ℝ := fun s ↦ optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s
      let g : S → ℝ := fun s ↦ γ * ∑ y, (M.prob s (πstar s) y - M.prob s (π s) y) *
        (optimalValue M γ hM hγ0 hγ1 y - W y)
      (∀ s, D s - γ * ∑ y, M.prob s (π s) y * D y ≤ g s) ∧
      0 ≤ D ∧ D ≤ mrpValue (transitionMatrix M π) (transitionMatrix_mem_rowStochastic hM π)
        hγ0 hγ1 g ∧
      (∀ κ c : ℝ, (∀ s, (∑ y, |M.prob s (πstar s) y - M.prob s (π s) y|) / 2 ≤ κ) →
        dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) ≤
          2 * γ * κ / (1 - γ) *
            dist (fun s ↦ optimalValue M γ hM hγ0 hγ1 s - W s) (fun _ ↦ c)) ∧
      ∀ K : ℝ, (∀ s, ∑ y, |M.prob s (πstar s) y - M.prob s (π s) y| ≤
          K * dist (optimalValue M γ hM hγ0 hγ1) W) →
        dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) ≤
          γ * K / (1 - γ) * dist (optimalValue M γ hM hγ0 hγ1) W ^ 2 := by
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  set Vp := policyValue M γ hM hγ0 hγ1 π with hVp
  have hTπ : ∀ (U : S → ℝ) s, policyBellman M γ π U s =
      M.reward s (π s) + γ * ∑ y, M.prob s (π s) y * U y := fun U s ↦ rfl
  have h1γ : 0 < 1 - γ := by linarith
  -- Item 1: the subgradient inequality.
  have item1 : ∀ (U : S → ℝ) s, bellman M γ W s - W s -
      ((U s - W s) - γ * ∑ y, M.prob s (π s) y * (U y - W y)) ≤ bellman M γ U s - U s := by
    intro U s
    have h1 := policyBellman_le_bellman (M := M) (γ := γ) π U s
    have h2 := congrFun hgreedy s
    rw [hTπ] at h1 h2
    have e : ∑ y, M.prob s (π s) y * (U y - W y) =
        ∑ y, M.prob s (π s) y * U y - ∑ y, M.prob s (π s) y * W y := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun y _ ↦ by ring
    rw [e]
    linarith
  refine ⟨item1, fun πstar hstar ↦ ?_⟩
  intro D g
  -- Item 2: the error after the step.
  have hVsfix : ∀ s, policyBellman M γ πstar Vs s = Vs s := fun s ↦ by
    have := congrFun (policyBellman_policyValue hM hγ0 hγ1 πstar) s
    rwa [hstar] at this
  have hVpfix : ∀ s, policyBellman M γ π Vp s = Vp s := fun s ↦
    congrFun (policyBellman_policyValue hM hγ0 hγ1 π) s
  have item2 : ∀ s, D s - γ * ∑ y, M.prob s (π s) y * D y ≤ g s := by
    intro s
    have h1 := hVsfix s
    have h2 := hVpfix s
    have h3 := policyBellman_le_bellman (M := M) (γ := γ) πstar W s
    rw [← hgreedy] at h3
    simp only [policyBellman, qValue] at h1 h2 h3
    have eD : ∑ y, M.prob s (π s) y * D y =
        ∑ y, M.prob s (π s) y * Vs y - ∑ y, M.prob s (π s) y * Vp y := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun y _ ↦ by simp only [D]; ring
    have eg : g s = γ * (∑ y, M.prob s (πstar s) y * Vs y - ∑ y, M.prob s (πstar s) y * W y -
        (∑ y, M.prob s (π s) y * Vs y - ∑ y, M.prob s (π s) y * W y)) := by
      simp only [g]
      congr 1
      rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ ↦ by ring
    rw [eD, eg]
    simp only [D]
    nlinarith
  -- Item 3: the error is nonnegative and below `(I - γ P^π)⁻¹ g`.
  have hD0 : 0 ≤ D := fun s ↦ sub_nonneg.2 (policyValue_le_optimalValue hM hγ0 hγ1 π s)
  have hDle : D ≤ mrpValue (transitionMatrix M π) (transitionMatrix_mem_rowStochastic hM π)
      hγ0 hγ1 g := le_mrpValue (transitionMatrix_mem_rowStochastic hM π) hγ0 hγ1 fun s ↦ by
    have := item2 s
    simp only [transitionMatrix, of_apply]
    linarith
  -- Item 4: the bound by total variation.
  have item4 : ∀ κ c : ℝ, (∀ s, (∑ y, |M.prob s (πstar s) y - M.prob s (π s) y|) / 2 ≤ κ) →
      dist Vs Vp ≤ 2 * γ * κ / (1 - γ) * dist (fun s ↦ Vs s - W s) (fun _ ↦ c) := by
    intro κ c hκ
    rcases isEmpty_or_nonempty S with hS | hS
    · have h1 : dist Vs Vp = 0 := dist_eq_zero.2 (Subsingleton.elim _ _)
      have h2 : dist (fun s ↦ Vs s - W s) (fun _ ↦ c) = 0 := dist_eq_zero.2 (Subsingleton.elim _ _)
      rw [h1, h2, mul_zero]
    obtain ⟨s₀⟩ := hS
    have hκ0 : 0 ≤ κ := (div_nonneg (sum_nonneg fun y _ ↦ abs_nonneg _) zero_le_two).trans (hκ s₀)
    set e := dist (fun s ↦ Vs s - W s) (fun _ ↦ c) with he
    have hfe : ∀ y, |Vs y - W y - c| ≤ e := fun y ↦ by
      have := dist_le_pi_dist (fun s ↦ Vs s - W s) (fun _ ↦ c) y
      rwa [Real.dist_eq] at this
    have hg : ∀ s, g s ≤ 2 * γ * κ * e := by
      intro s
      have hsum0 : ∑ y, (M.prob s (πstar s) y - M.prob s (π s) y) = 0 := by
        rw [sum_sub_distrib, hM.2, hM.2, sub_self]
      have e1 : ∑ y, (M.prob s (πstar s) y - M.prob s (π s) y) * (Vs y - W y) =
          ∑ y, (M.prob s (πstar s) y - M.prob s (π s) y) * (Vs y - W y - c) := by
        have : ∑ y, (M.prob s (πstar s) y - M.prob s (π s) y) * c = 0 := by
          rw [← sum_mul, hsum0, zero_mul]
        rw [← sub_zero (∑ y, _ * (Vs y - W y)), ← this, ← sum_sub_distrib]
        exact sum_congr rfl fun y _ ↦ by ring
      have e2 : ∑ y, (M.prob s (πstar s) y - M.prob s (π s) y) * (Vs y - W y - c) ≤
          (∑ y, |M.prob s (πstar s) y - M.prob s (π s) y|) * e := by
        rw [sum_mul]
        refine sum_le_sum fun y _ ↦ (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hfe y) (abs_nonneg _)
      have e3 : (∑ y, |M.prob s (πstar s) y - M.prob s (π s) y|) * e ≤ 2 * κ * e :=
        mul_le_mul_of_nonneg_right (by linarith [hκ s]) dist_nonneg
      simp only [g]
      rw [e1]
      calc γ * ∑ y, (M.prob s (πstar s) y - M.prob s (π s) y) * (Vs y - W y - c)
          ≤ γ * (2 * κ * e) := mul_le_mul_of_nonneg_left (e2.trans e3) hγ0
        _ = 2 * γ * κ * e := by ring
    have hmono := mrpValue_mono (transitionMatrix_mem_rowStochastic hM π) hγ0 hγ1
      (c := g) (d := fun _ ↦ 2 * γ * κ * e) hg
    rw [mrpValue_const] at hmono
    have hr : 0 ≤ 2 * γ * κ / (1 - γ) * e :=
      mul_nonneg (div_nonneg (by positivity) h1γ.le) dist_nonneg
    refine (dist_pi_le_iff hr).2 fun s ↦ ?_
    rw [Real.dist_eq, abs_of_nonneg (hD0 s)]
    calc D s ≤ _ := hDle s
      _ ≤ 2 * γ * κ * e / (1 - γ) := hmono s
      _ = 2 * γ * κ / (1 - γ) * e := by ring
  refine ⟨item2, hD0, hDle, item4, fun K hK ↦ ?_⟩
  -- Item 5: the quadratic form, with `c = 0`.
  have h := item4 (K * dist Vs W / 2) 0 fun s ↦ by linarith [hK s]
  rw [dist_sub_zero] at h
  calc dist Vs Vp ≤ 2 * γ * (K * dist Vs W / 2) / (1 - γ) * dist Vs W := h
    _ = γ * K / (1 - γ) * dist Vs W ^ 2 := by ring

-- If `V ≤ V*` and `γ ‖V* - V‖∞ < Δ`, every policy greedy for `V` is optimal.
omit [DecidableEq S] in
private lemma optimal_of_greedy_near (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {Δ : ℝ}
    (hΔ : ∀ s a, 0 < optimalValue M γ hM hγ0 hγ1 s - qValue M γ (optimalValue M γ hM hγ0 hγ1) s a →
      Δ ≤ optimalValue M γ hM hγ0 hγ1 s - qValue M γ (optimalValue M γ hM hγ0 hγ1) s a)
    {V : S → ℝ} (hV : V ≤ optimalValue M γ hM hγ0 hγ1)
    (hnear : γ * dist (optimalValue M γ hM hγ0 hγ1) V < Δ) {π' : S → A}
    (hπ' : policyBellman M γ π' V = bellman M γ V) :
    policyBellman M γ π' (optimalValue M γ hM hγ0 hγ1) = optimalValue M γ hM hγ0 hγ1 := by
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  have hfix : ∀ s, bellman M γ Vs s = Vs s := fun s ↦ congrFun (bellman_optimalValue hM hγ0 hγ1) s
  have hd : ∀ s, |V s - Vs s| ≤ dist Vs V := fun s ↦ by
    rw [abs_sub_comm, ← Real.dist_eq]
    exact dist_le_pi_dist Vs V s
  funext s
  set a := greedy M γ Vs s
  have ha : qValue M γ Vs s a = Vs s := (qValue_greedy Vs s).trans (hfix s)
  have h1 : qValue M γ V s (π' s) ≤ qValue M γ Vs s (π' s) := qValue_mono hM hγ0 hV s (π' s)
  have h2 : qValue M γ V s (π' s) = bellman M γ V s := congrFun hπ' s
  have h3 : qValue M γ V s a ≤ bellman M γ V s := le_sup' _ (mem_univ a)
  have h4 := (abs_le.1 (abs_qValue_sub_le hM hγ0 hd s a)).1
  have hle : qValue M γ Vs s (π' s) ≤ Vs s := (le_sup' (qValue M γ Vs s) (mem_univ _)).trans_eq
    (hfix s)
  change qValue M γ Vs s (π' s) = Vs s
  by_contra hne
  have hpos : 0 < Vs s - qValue M γ Vs s (π' s) := by
    rcases lt_or_eq_of_le hle with h | h
    · linarith
    · exact absurd h hne
  have := hΔ s (π' s) hpos
  linarith

omit [DecidableEq S] in
/-- **On a finite process with $0 \le \gamma < 1$ and $\Delta > 0$ at most every positive action
gap, one step of policy iteration makes the sup-norm error at most $\gamma^2 / \Delta$ times the
square of the previous one.** Let $M$ be a Markov decision process with finitely many states, a
finite nonempty set of actions, real rewards $r(s, a)$ and transition probabilities $p(s, a, y)$
that are nonnegative and sum to $1$ over $y$, and let $0 \le \gamma < 1$. For a map $\sigma$ from
states to actions let $T_\sigma V(s) = r(s, \sigma(s)) + \gamma \sum_y p(s, \sigma(s), y) V(y)$ and
$T V(s) = \max_a \big( r(s, a) + \gamma \sum_y p(s, a, y) V(y) \big)$; let $V^\sigma$ and $V^*$ be
the solutions of $T_\sigma V^\sigma = V^\sigma$ and $T V^* = V^*$, and $\|V\|_\infty = \max_s
|V(s)|$, with the norm taken to be zero on an empty state space. Let $Q^*(s, a) = r(s, a) + \gamma
\sum_y p(s, a, y) V^*(y)$, and let $\Delta > 0$ satisfy $\Delta \le V^*(s) - Q^*(s, a)$ whenever
$V^*(s) - Q^*(s, a) > 0$. Let $\pi$ be a map from states to actions and $\pi'$ a map with $T_{\pi'}
V^\pi = T V^\pi$ (one step of policy iteration). Then:

1. if $\gamma \|V^* - V^\pi\|_\infty < \Delta$, then $V^{\pi'} = V^*$;
2. $\|V^* - V^{\pi'}\|_\infty \le \frac{\gamma^2}{\Delta} \|V^* - V^\pi\|_\infty^2$;
3. if $\pi_0 = \pi$ and each $\pi_{k+1}$ satisfies $T_{\pi_{k+1}} V^{\pi_k} = T V^{\pi_k}$, then
   $x_k = \frac{\gamma^2}{\Delta} \|V^* - V^{\pi_k}\|_\infty$ satisfies $x_k \le x_0^{2^k}$ for
   every $k$.

Source: derived here. A quadratic bound for policy iteration under a Lipschitz bound on the
transition rows of greedy policies is due to M. L. Puterman and S. L. Brumelle, *On the convergence
of policy iteration in stationary dynamic programming*, Mathematics of Operations Research 4(1),
60–69, 1979 (not read; unverified); that condition does not apply to finite processes in general, as
noted in M. S. Santos and J. Rust, *Convergence properties of policy iteration*, SIAM Journal on
Control and Optimization 42(6), 2004, around equations (2.12) and (4.11) (not read; unverified), and
here the gap $\Delta$ takes its place. -/
theorem policyIteration_quadratic (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {Δ : ℝ}
    (hΔ0 : 0 < Δ)
    (hΔ : ∀ s a, 0 < optimalValue M γ hM hγ0 hγ1 s - qValue M γ (optimalValue M γ hM hγ0 hγ1) s a →
      Δ ≤ optimalValue M γ hM hγ0 hγ1 s - qValue M γ (optimalValue M γ hM hγ0 hγ1) s a) :
    (∀ π π' : S → A, policyBellman M γ π' (policyValue M γ hM hγ0 hγ1 π) =
        bellman M γ (policyValue M γ hM hγ0 hγ1 π) →
      (γ * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) < Δ →
        policyValue M γ hM hγ0 hγ1 π' = optimalValue M γ hM hγ0 hγ1) ∧
      dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π') ≤
        γ ^ 2 / Δ * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) ^ 2) ∧
    ∀ σ : ℕ → S → A, (∀ k, policyBellman M γ (σ (k + 1)) (policyValue M γ hM hγ0 hγ1 (σ k)) =
        bellman M γ (policyValue M γ hM hγ0 hγ1 (σ k))) → ∀ k,
      γ ^ 2 / Δ * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (σ k)) ≤
        (γ ^ 2 / Δ * dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (σ 0))) ^
          2 ^ k := by
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  have step : ∀ π π' : S → A, policyBellman M γ π' (policyValue M γ hM hγ0 hγ1 π) =
      bellman M γ (policyValue M γ hM hγ0 hγ1 π) →
      (γ * dist Vs (policyValue M γ hM hγ0 hγ1 π) < Δ →
        policyValue M γ hM hγ0 hγ1 π' = Vs) ∧
      dist Vs (policyValue M γ hM hγ0 hγ1 π') ≤
        γ ^ 2 / Δ * dist Vs (policyValue M γ hM hγ0 hγ1 π) ^ 2 := by
    intro π π' hπ'
    set Vp := policyValue M γ hM hγ0 hγ1 π with hVp
    set Vq := policyValue M γ hM hγ0 hγ1 π' with hVq
    set d := dist Vs Vp with hd
    have hVpVs : Vp ≤ Vs := policyValue_le_optimalValue hM hγ0 hγ1 π
    have item1 : γ * d < Δ → Vq = Vs := fun h ↦
      (eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 π'
        (optimal_of_greedy_near hM hγ0 hγ1 hΔ hVpVs h hπ')).symm
    refine ⟨item1, ?_⟩
    have hd0 : 0 ≤ d := dist_nonneg
    by_cases hc : γ * d < Δ
    · rw [item1 hc, dist_self]
      positivity
    · push Not at hc
      -- One step of policy iteration contracts by `γ`.
      have hle1 : Vp ≤ policyBellman M γ π' Vp := by
        rw [hπ']
        calc Vp = policyBellman M γ π Vp := (policyBellman_policyValue hM hγ0 hγ1 π).symm
          _ ≤ bellman M γ Vp := policyBellman_le_bellman π Vp
      have hle2 : policyBellman M γ π' Vp ≤ Vq :=
        le_policyValue_of_le_policyBellman hM hγ0 hγ1 π'
          (policyBellman_mono hM hγ0 π' hle1)
      have hVqVs : Vq ≤ Vs := policyValue_le_optimalValue hM hγ0 hγ1 π'
      have hdp : ∀ s, |Vs s - Vp s| ≤ d := fun s ↦ by
        rw [← Real.dist_eq]
        exact dist_le_pi_dist Vs Vp s
      have hgd : 0 ≤ γ * d := mul_nonneg hγ0 hd0
      have hcontr : dist Vs Vq ≤ γ * d := by
        refine (dist_pi_le_iff hgd).2 fun s ↦ ?_
        have h1 := (abs_le.1 (abs_bellman_sub_le hM hγ0 hdp s)).2
        rw [congrFun (bellman_optimalValue hM hγ0 hγ1) s, ← hπ'] at h1
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hVqVs s))]
        linarith [hle2 s]
      calc dist Vs Vq ≤ γ * d := hcontr
        _ = γ * d * 1 := (mul_one _).symm
        _ ≤ γ * d * (γ * d / Δ) := mul_le_mul_of_nonneg_left ((one_le_div hΔ0).2 hc) hgd
        _ = γ ^ 2 / Δ * d ^ 2 := by ring
  refine ⟨step, fun σ hσ k ↦ ?_⟩
  set x : ℕ → ℝ := fun k ↦ γ ^ 2 / Δ * dist Vs (policyValue M γ hM hγ0 hγ1 (σ k)) with hx
  have hx0 : ∀ k, 0 ≤ x k := fun k ↦ mul_nonneg (by positivity) dist_nonneg
  have hxs : ∀ k, x (k + 1) ≤ x k ^ 2 := fun k ↦ by
    have h := (step (σ k) (σ (k + 1)) (hσ k)).2
    calc x (k + 1) ≤ γ ^ 2 / Δ * (γ ^ 2 / Δ *
          dist Vs (policyValue M γ hM hγ0 hγ1 (σ k)) ^ 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = x k ^ 2 := by simp only [hx]; ring
  change x k ≤ x 0 ^ 2 ^ k
  induction k with
  | zero => simp
  | succ k ih =>
    calc x (k + 1) ≤ x k ^ 2 := hxs k
      _ ≤ (x 0 ^ 2 ^ k) ^ 2 := pow_le_pow_left₀ (hx0 k) ih 2
      _ = x 0 ^ 2 ^ (k + 1) := by rw [← pow_mul, pow_succ]

end Cslib.Algorithms.Lean.MarkovDecision
