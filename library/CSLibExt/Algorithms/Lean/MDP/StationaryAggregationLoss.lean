/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PolicyIteration
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The average loss under an invariant law, and approximations that keep averages

For a deterministic policy `π` of a finite discounted Markov decision process and a vector `d`
invariant under `π` (`∑ s, d(s) p(s, π s, y) = d(y)`), the `d`-average of the value of `π` is,
for every function `W` on the states, the `d`-average of `W` plus `1 / (1 - γ)` times the
`d`-average of the Bellman residual `T_π W - W`. If `W = F(T W)` for a map `F` that does not
increase sup-norm distances and keeps `d`-averages, and `π` is greedy for `W`, the residual has
`d`-average `0`, so `π` and `W` have the same `d`-average. When `d` is moreover a probability
vector, the `d`-average loss of `π` is at most `γ max (V* - W)`, hence at most
`γ / (1 - γ) ‖V* - F V*‖∞`: a factor `2 / (1 - γ)` better than the bound
`2 γ ‖V* - F V*‖∞ / (1 - γ)²` that holds in every state, which follows from item 2 of the second
theorem and `dist_optimalValue_policyValue_le_of_greedy` (derived in the tests). State
aggregation with weights given by `d` inside each cell is such a map (shown in the tests).

## Implementation notes

The sup norm is the norm of `S → ℝ`. The invariance of `d`, the properties of `F`, the equation
`W = F(T W)` and the greediness of `π` are hypotheses: the module does not claim that a triple
`(F, W, π)` exists for which `d` is invariant under `π`.

## References

* B. Van Roy, *Performance Loss Bounds for Approximate Value Iteration with State Aggregation*,
  Mathematics of Operations Research 31(2), 234–244, 2006, Theorem 5.1 and its proof, p. 238
  (Sections 4 and 5 read).
* G. J. Gordon, *Stable function approximation in dynamic programming*, ICML 1995, Theorem 5.1 (not
  read; unverified).
* J. N. Tsitsiklis and B. Van Roy, *Feature-based methods for large scale dynamic programming*,
  Machine Learning 22, 59–94, 1996 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] {M : MDP S A ℝ} {γ : ℝ}

-- Averaging against an invariant vector absorbs one transition of the policy.
private theorem sum_mul_sum_prob_mul_of_invariant {π : S → A} {d : S → ℝ}
    (hd : ∀ y, ∑ s, d s * M.prob s (π s) y = d y) (g : S → ℝ) :
    ∑ s, d s * ∑ y, M.prob s (π s) y * g y = ∑ y, d y * g y := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hd y, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **For a finite discounted Markov decision process with $0 \le \gamma < 1$, a deterministic
policy $\pi$ and a vector $d$ of any sign invariant under $\pi$, the $d$-average of the value of
$\pi$ is the $d$-average of any function $W$ plus $1/(1 - \gamma)$ times the $d$-average of the
Bellman residual of $W$.**

Let $M$ be a Markov decision process with finitely many states, a nonempty finite set of actions,
real rewards $r(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to
$1$ over $s'$, and let $0 \le \gamma < 1$. Let $\pi$ be a deterministic policy with value $V^\pi$
and Bellman operator $(T_\pi W)(s) = r(s, \pi(s)) + \gamma \sum_{s'} P(s, \pi(s), s') W(s')$, let
$T$ be the Bellman optimality operator,
$(TW)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s') W(s')\bigr)$, and $V^*$ the optimal
value. Let $d$ be a real function on the states, of any sign, invariant under $\pi$:
$\sum_s d(s) P(s, \pi(s), y) = d(y)$ for every state $y$. Then:

1. for every real function $W$ on the states,
   $$\sum_s d(s) V^\pi(s) = \sum_s d(s) W(s) + \frac{1}{1 - \gamma} \sum_s d(s)
   \bigl((T_\pi W)(s) - W(s)\bigr);$$
2. if moreover $T_\pi W = TW$ ($\pi$ is greedy for $W$), then
   $$\sum_s d(s) \bigl(V^*(s) - V^\pi(s)\bigr) = \sum_s d(s) \bigl(V^*(s) - W(s)\bigr) -
   \frac{1}{1 - \gamma} \sum_s d(s) \bigl((TW)(s) - W(s)\bigr).$$

Source: the case $W = 0$ of item 1 for an invariant probability vector $d$, $\sum_s d(s) V^\pi(s) =
\frac{1}{1 - \gamma} \sum_s d(s) r(s, \pi(s))$, is used in B. Van Roy, *Performance Loss Bounds for
Approximate Value Iteration with State Aggregation*, Mathematics of Operations Research 31(2),
234–244, 2006, proof of Theorem 5.1, p. 238 (read). Derived here: item 1 for every $W$ and every
invariant $d$ of any sign, and item 2. -/
theorem sum_mul_policyValue_eq_of_invariant [Fintype A] [Nonempty A] (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A) (d : S → ℝ)
    (hd : ∀ y, ∑ s, d s * M.prob s (π s) y = d y) :
    (∀ W : S → ℝ, ∑ s, d s * policyValue M γ hM hγ0 hγ1 π s =
      ∑ s, d s * W s + (∑ s, d s * (policyBellman M γ π W s - W s)) / (1 - γ)) ∧
    ∀ W : S → ℝ, policyBellman M γ π W = bellman M γ W →
      ∑ s, d s * (optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s) =
        ∑ s, d s * (optimalValue M γ hM hγ0 hγ1 s - W s) -
          (∑ s, d s * (bellman M γ W s - W s)) / (1 - γ) := by
  have h1γ : (1 - γ) ≠ 0 := by linarith
  set V := policyValue M γ hM hγ0 hγ1 π
  have item1 : ∀ W : S → ℝ, ∑ s, d s * V s =
      ∑ s, d s * W s + (∑ s, d s * (policyBellman M γ π W s - W s)) / (1 - γ) := by
    intro W
    have hD : ∀ s, V s - W s = (policyBellman M γ π W s - W s) +
        γ * ∑ y, M.prob s (π s) y * (V y - W y) := fun s => by
      have h := congrFun (policyBellman_policyValue hM hγ0 hγ1 π) s
      simp only [policyBellman, qValue] at h ⊢
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hsum : ∑ s, d s * (V s - W s) = ∑ s, d s * (policyBellman M γ π W s - W s) +
        γ * ∑ s, d s * (V s - W s) := by
      calc ∑ s, d s * (V s - W s) = ∑ s, (d s * (policyBellman M γ π W s - W s) +
            γ * (d s * ∑ y, M.prob s (π s) y * (V y - W y))) :=
            Finset.sum_congr rfl fun s _ => by rw [hD s]; ring
        _ = ∑ s, d s * (policyBellman M γ π W s - W s) +
            γ * ∑ s, d s * ∑ y, M.prob s (π s) y * (V y - W y) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = _ := by rw [sum_mul_sum_prob_mul_of_invariant hd (fun y => V y - W y)]
    have hVW : ∑ s, d s * (V s - W s) =
        (∑ s, d s * (policyBellman M γ π W s - W s)) / (1 - γ) := by
      rw [eq_div_iff h1γ]
      linarith
    rw [← hVW, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  refine ⟨item1, fun W hW => ?_⟩
  have h := item1 W
  rw [hW] at h
  simp only [mul_sub, Finset.sum_sub_distrib] at h ⊢
  linarith

/-- **For a finite discounted Markov decision process with $0 \le \gamma < 1$, a map $F$ that does
not increase sup-norm distances and keeps $d$-averages, a function $W = F(TW)$, a policy $\pi$
greedy for $W$ and a probability vector $d$ invariant under $\pi$, the $d$-average loss of $\pi$ is
at most $\gamma \|V^* - FV^*\|_\infty / (1 - \gamma)$.**

Let $M$ be a Markov decision process with finitely many states, a nonempty finite set of actions,
real rewards and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over
$s'$, and let $0 \le \gamma < 1$. Write $T$ for the Bellman optimality operator, $(TW)(s) = \max_a
\bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s') W(s')\bigr)$, $T_\pi$ for the Bellman operator of a
deterministic policy $\pi$, $V^*$ for the optimal value, $V^\pi$ for the value of $\pi$, and
$\|U\|_\infty = \max_s |U(s)|$, with $\|U\|_\infty=0$ when there are no states. Let $d$ be a real
function on the states and $F$ a map from real functions on the states to real functions on the
states such that $\|FU - FU'\|_\infty \le \|U - U'\|_\infty$ and $\sum_s d(s) (FU)(s) = \sum_s d(s)
U(s)$ for all $U, U'$. Let $W$ satisfy $W = F(TW)$, let $\pi$ be greedy for $W$ ($T_\pi W = TW$),
and suppose that $d$ is invariant under $\pi$: $\sum_s d(s) P(s, \pi(s), y) = d(y)$ for every state
$y$. Then:

1. $\sum_s d(s) V^\pi(s) = \sum_s d(s) W(s)$;
2. $\|V^* - W\|_\infty \le \|V^* - FV^*\|_\infty / (1 - \gamma)$;
3. if $d \ge 0$ and $\sum_s d(s) = 1$, then $0 \le \sum_s d(s) \bigl(V^*(s) - V^\pi(s)\bigr)$;
   this average is at most $\gamma m$ for every real $m$ with $V^*(s) - W(s) \le m$ for every
   state $s$; it is at most $\frac{\gamma}{1 - \gamma} \|V^* - FV^*\|_\infty$; and it is at most
   $\frac{2\gamma}{1 - \gamma} \|V^* - f\|_\infty$ for every $f$ with $Ff = f$.

Source: the last bound of item 3 follows from G. J. Gordon, *Stable function approximation in
dynamic programming*, ICML 1995, Theorem 5.1 (not read; unverified), stated there for every map that
does not increase max-norm distances: if $f = Ff$ and $\|V^* - f\|_\infty = \varepsilon$, the fixed
point $V_0$ of $T \circ F$ has $\|V^* - F V_0\|_\infty \le 2\varepsilon + 2\gamma\varepsilon/(1 -
\gamma)$; with $W = F V_0$, so that $W = F(TW)$, the averaging step of B. Van Roy, *Performance Loss
Bounds for Approximate Value Iteration with State Aggregation*, Mathematics of Operations Research
31(2), 234–244, 2006, proof of Theorem 5.1, p. 238 (read), which uses only the invariance of $d$,
gives item 1 and then the bound. Van Roy's Theorem 5.1 (read) states the last bound for state
aggregation, with weights given inside each cell by an invariant law of the greedy policy that
charges every cell, in cost form. Item 2 is the classical bound for maps that do not increase
sup-norm distances, which Van Roy credits to Gordon (ICML 1995) and to J. N. Tsitsiklis and B. Van
Roy, *Feature-based methods for large scale dynamic programming*, Machine Learning 22, 59–94, 1996
(not read; unverified). Derived here: the bound by $\gamma m$ in item 3, the bound by
$\frac{\gamma}{1 - \gamma} \|V^* - FV^*\|_\infty$ in item 3, and the treatment of cells of weight
$0$ for state aggregation (in the tests). -/
theorem sum_mul_optimalValue_sub_policyValue_le_of_averagePreserving [Fintype A] [Nonempty A]
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (F : (S → ℝ) → S → ℝ) (d : S → ℝ)
    (hF : ∀ U V : S → ℝ, ‖F U - F V‖ ≤ ‖U - V‖) (hFd : ∀ U, ∑ s, d s * F U s = ∑ s, d s * U s)
    {W : S → ℝ} (hW : F (bellman M γ W) = W) {π : S → A}
    (hgreedy : policyBellman M γ π W = bellman M γ W)
    (hd : ∀ y, ∑ s, d s * M.prob s (π s) y = d y) :
    ∑ s, d s * policyValue M γ hM hγ0 hγ1 π s = ∑ s, d s * W s ∧
    ‖optimalValue M γ hM hγ0 hγ1 - W‖ ≤
      ‖optimalValue M γ hM hγ0 hγ1 - F (optimalValue M γ hM hγ0 hγ1)‖ / (1 - γ) ∧
    ((∀ s, 0 ≤ d s) → ∑ s, d s = 1 →
      0 ≤ ∑ s, d s * (optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s) ∧
      (∀ m : ℝ, (∀ s, optimalValue M γ hM hγ0 hγ1 s - W s ≤ m) →
        ∑ s, d s * (optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s) ≤ γ * m) ∧
      ∑ s, d s * (optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s) ≤
        γ / (1 - γ) * ‖optimalValue M γ hM hγ0 hγ1 - F (optimalValue M γ hM hγ0 hγ1)‖ ∧
      ∀ f : S → ℝ, F f = f →
        ∑ s, d s * (optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s) ≤
          2 * γ / (1 - γ) * ‖optimalValue M γ hM hγ0 hγ1 - f‖) := by
  have h1γ : 0 < 1 - γ := by linarith
  set Vs := optimalValue M γ hM hγ0 hγ1
  set Vp := policyValue M γ hM hγ0 hγ1 π
  have hTV : bellman M γ Vs = Vs := bellman_optimalValue hM hγ0 hγ1
  -- the residual of `W` has `d`-average `0`
  have hsumW : ∑ s, d s * W s = ∑ s, d s * bellman M γ W s := by
    conv_lhs => rw [← hW]
    exact hFd _
  have hres : ∑ s, d s * (bellman M γ W s - W s) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hsumW, sub_self]
  have item1 : ∑ s, d s * Vp s = ∑ s, d s * W s := by
    have h := (sum_mul_policyValue_eq_of_invariant hM hγ0 hγ1 π d hd).1 W
    rw [hgreedy, hres, zero_div, add_zero] at h
    exact h
  -- the approximation error
  have item2 : ‖Vs - W‖ ≤ ‖Vs - F Vs‖ / (1 - γ) := by
    have hT : dist (bellman M γ Vs) (bellman M γ W) ≤ γ * dist Vs W := by
      have := (bellman_contracting hM hγ0 hγ1).dist_le_mul Vs W
      rwa [Real.coe_toNNReal γ hγ0] at this
    rw [dist_eq_norm, dist_eq_norm] at hT
    have e : Vs - W = (Vs - F Vs) + (F (bellman M γ Vs) - F (bellman M γ W)) := by
      rw [hTV, hW]; abel
    have h1 : ‖Vs - W‖ ≤ ‖Vs - F Vs‖ + ‖F (bellman M γ Vs) - F (bellman M γ W)‖ := by
      rw [e]; exact norm_add_le _ _
    have h2 := hF (bellman M γ Vs) (bellman M γ W)
    set a := ‖Vs - W‖
    set b := ‖Vs - F Vs‖
    set c := ‖F (bellman M γ Vs) - F (bellman M γ W)‖
    set e' := ‖bellman M γ Vs - bellman M γ W‖
    have h3 : a ≤ b + γ * a := by linarith
    rw [le_div_iff₀ h1γ]
    linarith
  refine ⟨item1, item2, fun hd0 hd1 => ?_⟩
  have hloss : ∑ s, d s * (Vs s - Vp s) = ∑ s, d s * (bellman M γ Vs s - bellman M γ W s) := by
    simp only [mul_sub, Finset.sum_sub_distrib, item1, hsumW, hTV]
  have hm : ∀ m : ℝ, (∀ s, Vs s - W s ≤ m) → ∑ s, d s * (Vs s - Vp s) ≤ γ * m := by
    intro m hVm
    have hpt : ∀ s, bellman M γ Vs s - bellman M γ W s ≤ γ * m := by
      intro s
      have hle : bellman M γ Vs s ≤ bellman M γ W s + γ * m :=
        Finset.sup'_le _ _ fun a _ => by
          have hq : qValue M γ W s a ≤ bellman M γ W s := Finset.le_sup' (qValue M γ W s)
            (Finset.mem_univ a)
          have hd' : qValue M γ Vs s a - qValue M γ W s a ≤ γ * m := by
            have e : qValue M γ Vs s a - qValue M γ W s a =
                γ * ∑ y, M.prob s a y * (Vs y - W y) := by
              simp only [qValue, mul_sub, Finset.sum_sub_distrib]; ring
            rw [e]
            refine mul_le_mul_of_nonneg_left ?_ hγ0
            calc ∑ y, M.prob s a y * (Vs y - W y) ≤ ∑ y, M.prob s a y * m :=
                  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hVm y) (hM.1 s a y)
              _ = m := by rw [← Finset.sum_mul, hM.2 s a, one_mul]
          linarith
      linarith
    rw [hloss]
    calc ∑ s, d s * (bellman M γ Vs s - bellman M γ W s) ≤ ∑ s, d s * (γ * m) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) (hd0 s)
      _ = γ * m := by rw [← Finset.sum_mul, hd1, one_mul]
  have hnorm : ∑ s, d s * (Vs s - Vp s) ≤ γ / (1 - γ) * ‖Vs - F Vs‖ := by
    have h := hm ‖Vs - W‖ fun s => by
      have := norm_le_pi_norm (Vs - W) s
      rw [Pi.sub_apply, Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this
    calc _ ≤ γ * ‖Vs - W‖ := h
      _ ≤ γ * (‖Vs - F Vs‖ / (1 - γ)) := mul_le_mul_of_nonneg_left item2 hγ0
      _ = γ / (1 - γ) * ‖Vs - F Vs‖ := by ring
  refine ⟨Finset.sum_nonneg fun s _ => mul_nonneg (hd0 s)
    (sub_nonneg.2 (policyValue_le_optimalValue hM hγ0 hγ1 π s)), hm, hnorm, fun f hf => ?_⟩
  have hf2 : ‖Vs - F Vs‖ ≤ 2 * ‖Vs - f‖ := by
    have e : Vs - F Vs = (Vs - f) + (F f - F Vs) := by rw [hf]; abel
    have h1 : ‖Vs - F Vs‖ ≤ ‖Vs - f‖ + ‖F f - F Vs‖ := by rw [e]; exact norm_add_le _ _
    have h2 := hF f Vs
    rw [norm_sub_rev f Vs] at h2
    linarith
  calc _ ≤ γ / (1 - γ) * ‖Vs - F Vs‖ := hnorm
    _ ≤ γ / (1 - γ) * (2 * ‖Vs - f‖) :=
        mul_le_mul_of_nonneg_left hf2 (div_nonneg hγ0 h1γ.le)
    _ = 2 * γ / (1 - γ) * ‖Vs - f‖ := by ring

end Cslib.Algorithms.Lean.MarkovDecision
