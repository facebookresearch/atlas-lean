/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.DiscountedLP

/-!
# Error bound for the approximate linear program

The exact linear program of a finite discounted Markov decision process minimises a weighted sum
`∑ s, c s * V s` over the feasible value tables, those with `qValue M γ V s a ≤ V s` for every
state and action; the optimal value `V*` is the least feasible table
(`isLeast_primalFeasible`). The approximate linear program restricts the tables to a class `F`,
such as the span of a few features. When `F` is closed under adding constants, a feasible table
whose cost is at most that of every feasible member of `F` lies above `V*`, and its weighted
`ℓ₁` distance to `V*` is at most `2 / (1 - γ)` times the total weight times any uniform bound on
the distance from `V*` to a member of `F`.

The proof shifts a member `V` of `F` within `ε` of `V*` at every state by the constant
`κ = (1 + γ) ε / (1 - γ)`: the shifted table is feasible, so it costs at least as much as the
minimiser, and it lies within `ε + κ = 2 ε / (1 - γ)` of `V*`.

## Main statements

* `approximateLP_error_bound`: the minimiser lies above `V*`, and the error bound.

## References

* D. P. de Farias and B. Van Roy, *The Linear Programming Approach to Approximate Dynamic
  Programming*, Operations Research, 2003 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.DiscountedLP

open Finset

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

/-- **Error bound for the approximate linear program.** Let $M$ be a Markov decision process
with a finite set of states $S$, a finite nonempty set of actions $A$, real rewards $r(s, a)$ and
nonnegative transition probabilities $P(s' \mid s, a)$ summing to one over $s'$, and let
$0 \le \gamma < 1$. Call a table $V : S \to \mathbb{R}$ feasible if
$r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, V(s') \le V(s)$ for every state $s$ and action $a$,
and let $V^*$ be the optimal value, the unique fixed point of the Bellman optimality operator.
Let $\mathcal{F}$ be a set of tables such that $V + k$ lies in
$\mathcal{F}$ for every $V \in \mathcal{F}$ and every real constant $k$, let
$c : S \to [0, \infty)$ be weights, and let $\tilde V$ be a feasible table with
$\sum_s c(s)\, \tilde V(s) \le \sum_s c(s)\, V(s)$ for every feasible $V \in \mathcal{F}$, for
instance a member of $\mathcal{F}$ that minimises this weighted sum over the feasible members of
$\mathcal{F}$. Then

1. $\tilde V(s) \ge V^*(s)$ for every state $s$;
2. for every $V \in \mathcal{F}$ and every real $\varepsilon$ with
   $|V(s) - V^*(s)| \le \varepsilon$ for all states $s$,

   $$\sum_{s \in S} c(s)\, \bigl|\tilde V(s) - V^*(s)\bigr| \le \frac{2}{1 - \gamma}
     \Bigl(\sum_{s \in S} c(s)\Bigr)\, \varepsilon.$$

Source: derived here. Background: D. P. de Farias and B. Van Roy, *The Linear Programming
Approach to Approximate Dynamic Programming*, Operations Research, 2003 (not read;
unverified). -/
theorem approximateLP_error_bound (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {F : Set (S → ℝ)} (hF : ∀ V ∈ F, ∀ k : ℝ, (V + fun _ => k) ∈ F) {c : S → ℝ}
    (hc : ∀ s, 0 ≤ c s) {Vt : S → ℝ} (hVt : PrimalFeasible M γ Vt)
    (hmin : ∀ V ∈ F, PrimalFeasible M γ V → ∑ s, c s * Vt s ≤ ∑ s, c s * V s) :
    optimalValue M γ hM hγ0 hγ1 ≤ Vt ∧
      ∀ V ∈ F, ∀ ε : ℝ, (∀ s, |V s - optimalValue M γ hM hγ0 hγ1 s| ≤ ε) →
        ∑ s, c s * |Vt s - optimalValue M γ hM hγ0 hγ1 s| ≤ 2 / (1 - γ) * (∑ s, c s) * ε := by
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  have hlow : Vs ≤ Vt := (isLeast_primalFeasible hM hγ0 hγ1).2 hVt
  refine ⟨hlow, fun V hV ε hdist => ?_⟩
  have hγ' : 0 < 1 - γ := sub_pos.2 hγ1
  set κ := (1 + γ) * ε / (1 - γ) with hκ
  set V' : S → ℝ := V + fun _ => κ with hV'
  have hV'_apply : ∀ s, V' s = V s + κ := fun s => rfl
  -- The shifted table `V + κ` is feasible.
  have hfeas : PrimalFeasible M γ V' := by
    intro s a
    have hsum : ∑ s', M.prob s a s' * V' s' = ∑ s', M.prob s a s' * V s' + κ := by
      simp only [hV'_apply, mul_add, sum_add_distrib, ← sum_mul, hM.2 s a, one_mul]
    have hup : ∑ s', M.prob s a s' * V s' ≤ ∑ s', M.prob s a s' * Vs s' + ε := by
      calc ∑ s', M.prob s a s' * V s' ≤ ∑ s', M.prob s a s' * (Vs s' + ε) :=
            sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left
              (by linarith [(abs_le.1 (hdist s')).2]) (hM.1 s a s')
        _ = ∑ s', M.prob s a s' * Vs s' + ε := by
            simp only [mul_add, sum_add_distrib, ← sum_mul, hM.2 s a, one_mul]
    have hstar : qValue M γ Vs s a ≤ Vs s := (isLeast_primalFeasible hM hγ0 hγ1).1 s a
    have hVs_le : Vs s ≤ V s + ε := by linarith [(abs_le.1 (hdist s)).1]
    have hkey : (1 + γ) * ε = (1 - γ) * κ := by
      rw [hκ]
      field_simp
    simp only [qValue] at hstar ⊢
    rw [hsum, hV'_apply]
    nlinarith [mul_le_mul_of_nonneg_left hup hγ0]
  -- Its cost bounds the cost of the minimiser.
  have hcost := hmin V' (hF V hV κ) hfeas
  have habs : ∀ s, |Vt s - Vs s| = Vt s - Vs s := fun s => abs_of_nonneg (sub_nonneg.2 (hlow s))
  calc ∑ s, c s * |Vt s - Vs s| = ∑ s, c s * Vt s - ∑ s, c s * Vs s := by
        simp only [habs, mul_sub, sum_sub_distrib]
    _ ≤ ∑ s, c s * V' s - ∑ s, c s * Vs s := by linarith
    _ = ∑ s, c s * (V s - Vs s + κ) := by
        simp only [hV'_apply, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
        ring
    _ ≤ ∑ s, c s * (ε + κ) := sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (hdist s)).2]) (hc s)
    _ = 2 / (1 - γ) * (∑ s, c s) * ε := by
        rw [← sum_mul, hκ]
        field_simp
        ring

end Cslib.Algorithms.Lean.MarkovDecision.DiscountedLP
