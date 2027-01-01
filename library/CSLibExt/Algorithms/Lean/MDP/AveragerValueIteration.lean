/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.GreedyPolicyBound

/-!
# Value iteration with averagers and Lipschitz approximations

Value iteration with function approximation replaces each Bellman update `T V` by `F (T V)`,
where the approximation map `F` sends value functions to value functions. When `F` is
`L`-Lipschitz in the sup norm with `L γ < 1`, the composed map `F ∘ T` is an `L γ`-contraction.
So the iteration converges geometrically to the unique fixed point `W` of `F ∘ T`
(`averagerValueIteration`). Its distance to the optimal value `V*` is at most
`‖V* - F V*‖ / (1 - L γ)`, at most `(1 + L)` times the distance from `V*` to any fixed point of
`F` divided by `1 - L γ`, and every policy greedy for `W` loses at most
`2 γ ‖V* - F V*‖ / ((1 - γ) (1 - L γ))` (`dist_optimalValue_le_of_averager`).

The case `L = 1` covers the averagers, the non-expansive maps such as `V ↦ D V + c` with `D`
nonnegative with row sums at most `1`, as in state aggregation, interpolation and nearest neighbours
(only the form `V ↦ D V + c` is formalized, in the tests). There `L γ = γ` for every discount, and
the convergence and the bound by `2 / (1 - γ)` times the distance from `V*` to a fixed point of `F`
are Theorems 3.1 and 5.1 of Gordon (1995), whose Theorem 3.2 shows that averagers do not increase
sup-norm distances (not read; unverified).

## Implementation notes

Value functions carry the sup distance of the finite product `S → ℝ`, as in
`CSLibExt.Algorithms.Lean.MDP.ValueIteration`; `F` is `LipschitzWith L` with `L : ℝ≥0`. The
contraction is `bellman_contracting` composed with `F`, and the greedy bound is
`dist_optimalValue_policyValue_le_of_greedy`.

## References

* G. J. Gordon, *Stable Function Approximation in Dynamic Programming*, Machine Learning Proceedings
  1995, 261–268, Theorems 3.1, 3.2 and 5.1 (not read; unverified).
* J. N. Tsitsiklis and B. Van Roy, *Feature-Based Methods for Large Scale Dynamic Programming*,
  Machine Learning 22, 59–94, 1996 (not read; unverified).
* S. P. Singh and R. C. Yee, *An Upper Bound on the Loss from Approximate Optimal-Value Functions*,
  Machine Learning 16(3), 227–233, 1994 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology
open scoped NNReal

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

-- An `L`-Lipschitz map after the Bellman operator is an `L γ`-contraction when `L γ < 1`.
private theorem contractingWith_comp_bellman (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {F : (S → ℝ) → S → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (hL : (L : ℝ) * γ < 1) :
    ContractingWith (L * γ.toNNReal) (F ∘ bellman M γ) := by
  have h := bellman_contracting hM hγ0 hγ1
  refine ⟨?_, hF.comp h.2⟩
  rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal γ hγ0]
  exact hL

/-- **For a finite discounted Markov decision process with $0 \le \gamma < 1$ and a map $F$ on value
functions that is $L$-Lipschitz in the sup norm with $L \gamma < 1$, value iteration with $F$
converges at the rate $(L\gamma)^k$ to the unique fixed point of $F \circ T$.**

Let $S$ and $\mathcal A$ be finite sets of states and actions, $\mathcal A$ nonempty, with real
rewards $r(s, a)$ and transition probabilities $P(s' \mid s, a)$, let $0 \le \gamma < 1$, and let
$T$ be the Bellman optimality operator,
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) V(s')\bigr)$. Value functions
$V : S \to \mathbb{R}$ carry the sup norm $\|V\| = \max_s |V(s)|$. Let $F$ be a map on value
functions and $L \ge 0$ a constant with $\|F U - F V\| \le L \|U - V\|$ for all $U, V$ and
$L \gamma < 1$. Then there is a unique value function $W$ with $W = F T W$, and for every value
function $V_0$ the iterates $V_{k+1} = F T V_k$ satisfy $\|V_k - W\| \le (L \gamma)^k \|V_0 - W\|$
for every $k$ and converge to $W$.

Source: for $L = 1$ the theorem is G. J. Gordon, *Stable Function Approximation in Dynamic
Programming*, Machine Learning Proceedings 1995, 261–268, Theorem 3.1 (not read; unverified), there
for maps that do not increase max-norm distances. J. N. Tsitsiklis and B. Van Roy, *Feature-Based
Methods for Large Scale Dynamic Programming*, Machine Learning 22, 59–94, 1996 (not read;
unverified), also has convergence results of this type for such maps. Derived here: the form for
$L$-Lipschitz maps with $L \gamma < 1$. -/
theorem averagerValueIteration (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {F : (S → ℝ) → S → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (hL : (L : ℝ) * γ < 1) :
    ∃ W : S → ℝ, F (bellman M γ W) = W ∧ (∀ W', F (bellman M γ W') = W' → W' = W) ∧
      ∀ V : S → ℝ,
        (∀ k : ℕ, dist ((F ∘ bellman M γ)^[k] V) W ≤ ((L : ℝ) * γ) ^ k * dist V W) ∧
        Tendsto (fun k => (F ∘ bellman M γ)^[k] V) atTop (𝓝 W) := by
  have hC := contractingWith_comp_bellman hM hγ0 hγ1 hF hL
  set W := ContractingWith.fixedPoint _ hC
  have hW : F (bellman M γ W) = W := ContractingWith.fixedPoint_isFixedPt hC
  have hLγ : 0 ≤ (L : ℝ) * γ := mul_nonneg L.2 hγ0
  refine ⟨W, hW, fun W' hW' => ContractingWith.fixedPoint_unique hC hW', fun V => ⟨?_, ?_⟩⟩
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc dist ((F ∘ bellman M γ) ((F ∘ bellman M γ)^[k] V)) W
          = dist ((F ∘ bellman M γ) ((F ∘ bellman M γ)^[k] V)) ((F ∘ bellman M γ) W) := by
            simp only [Function.comp_apply, hW]
        _ ≤ (L : ℝ) * γ * dist ((F ∘ bellman M γ)^[k] V) W := by
            have := hC.dist_le_mul ((F ∘ bellman M γ)^[k] V) W
            rwa [NNReal.coe_mul, Real.coe_toNNReal γ hγ0] at this
        _ ≤ (L : ℝ) * γ * (((L : ℝ) * γ) ^ k * dist V W) := mul_le_mul_of_nonneg_left ih hLγ
        _ = (L : ℝ) * γ * ((L : ℝ) * γ) ^ k * dist V W := by ring
  · exact hC.tendsto_iterate_fixedPoint V

/-- **For a finite discounted Markov decision process with $0 \le \gamma < 1$ and a map $F$ on value
functions that is $L$-Lipschitz in the sup norm with $L \gamma < 1$, the fixed point $W$ of
$F \circ T$ is within $\|V^* - F V^*\| / (1 - L \gamma)$ of the optimal value $V^*$, and every
policy greedy for $W$ loses at most $2 \gamma \|V^* - F V^*\| / ((1 - \gamma)(1 - L \gamma))$.**

Let $S$ and $\mathcal A$ be finite sets of states and actions, $\mathcal A$ nonempty, with real
rewards $r(s, a)$ and transition probabilities $P(s' \mid s, a)$, let $0 \le \gamma < 1$, let $T$ be
the Bellman optimality operator,
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) V(s')\bigr)$, and let $V^*$ be
the optimal value, the solution of $V^* = T V^*$. Value functions $V : S \to \mathbb{R}$ carry the
sup norm $\|V\| = \max_s |V(s)|$. Let $F$ be a map on value functions and $L \ge 0$ a constant with
$\|F U - F V\| \le L \|U - V\|$ for all $U, V$ and $L \gamma < 1$, and let $W = F T W$. Then:

1. $\|V^* - W\| \le \|V^* - F V^*\| / (1 - L \gamma)$;
2. $\|V^* - W\| \le (1 + L) \|V^* - f\| / (1 - L \gamma)$ for every $f$ with $F f = f$;
3. every deterministic stationary policy $\pi$ that is greedy for $W$, meaning that
   $\pi(s)$ maximizes $r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) W(s')$ in every state $s$, has
   value $V^\pi$ with
   $\|V^* - V^\pi\| \le 2 \gamma \|V^* - F V^*\| / ((1 - \gamma)(1 - L \gamma))$, and
   $\|V^* - V^\pi\| \le 2 \gamma (1 + L) \|V^* - f\| / ((1 - \gamma)(1 - L \gamma))$ for every
   $f$ with $F f = f$.

Source: for $L = 1$, item 2 is G. J. Gordon, *Stable Function Approximation in Dynamic Programming*,
Machine Learning Proceedings 1995, 261–268, Theorem 5.1 (not read; unverified): for a fixed point
$f$ of $F$ with $\|V^* - f\| = \varepsilon$, the fixed point $W$ of $F \circ T$ satisfies
$\|V^* - W\| \le 2\varepsilon + 2\gamma\varepsilon/(1 - \gamma) = 2\varepsilon/(1 - \gamma)$; the
second bound of item 3, for greedy policies, then follows, as noted there with a citation of S. P.
Singh and R. C. Yee, *An Upper Bound on the Loss from Approximate Optimal-Value Functions*, Machine
Learning 16(3), 227–233, 1994 (not read; unverified). J. N. Tsitsiklis and B. Van Roy,
*Feature-Based Methods for Large Scale Dynamic Programming*, Machine Learning 22, 59–94, 1996 (not
read; unverified), also has error bounds of this type. Derived here: the form for $L$-Lipschitz maps
with $L \gamma < 1$, item 1 and the first bound of item 3, which use $\|V^* - F V^*\|$. -/
theorem dist_optimalValue_le_of_averager (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {F : (S → ℝ) → S → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (hL : (L : ℝ) * γ < 1)
    {W : S → ℝ} (hW : F (bellman M γ W) = W) :
    dist (optimalValue M γ hM hγ0 hγ1) W ≤
        dist (optimalValue M γ hM hγ0 hγ1) (F (optimalValue M γ hM hγ0 hγ1)) / (1 - L * γ) ∧
      (∀ f, F f = f → dist (optimalValue M γ hM hγ0 hγ1) W ≤
        (1 + L) * dist (optimalValue M γ hM hγ0 hγ1) f / (1 - L * γ)) ∧
      ∀ π : S → A, policyBellman M γ π W = bellman M γ W →
        dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) ≤
            2 * γ * dist (optimalValue M γ hM hγ0 hγ1) (F (optimalValue M γ hM hγ0 hγ1)) /
              ((1 - γ) * (1 - L * γ)) ∧
          ∀ f, F f = f → dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) ≤
            2 * γ * (1 + L) * dist (optimalValue M γ hM hγ0 hγ1) f /
              ((1 - γ) * (1 - L * γ)) := by
  set V := optimalValue M γ hM hγ0 hγ1
  have h1γ : 0 < 1 - γ := by linarith
  have h1L : 0 < 1 - (L : ℝ) * γ := by linarith
  have hT : bellman M γ V = V := bellman_optimalValue hM hγ0 hγ1
  -- `‖V* - W‖ ≤ ‖V* - F V*‖ + L γ ‖V* - W‖`
  have hmain : dist V W ≤ dist V (F V) / (1 - L * γ) := by
    rw [le_div_iff₀ h1L]
    have hc := (contractingWith_comp_bellman hM hγ0 hγ1 hF hL).dist_le_mul V W
    rw [NNReal.coe_mul, Real.coe_toNNReal γ hγ0] at hc
    have htri := dist_triangle V (F V) W
    have : dist (F V) W ≤ L * γ * dist V W := by
      conv_lhs => rw [← hT, ← hW]
      exact hc
    nlinarith
  -- `‖V* - F V*‖ ≤ (1 + L) ‖V* - f‖` for a fixed point `f` of `F`
  have hfix : ∀ f, F f = f → dist V (F V) ≤ (1 + L) * dist V f := fun f hf => by
    have h := hF.dist_le_mul f V
    rw [hf, dist_comm f V] at h
    linarith [dist_triangle V f (F V)]
  have hfixW : ∀ f, F f = f → dist V W ≤ (1 + L) * dist V f / (1 - L * γ) := fun f hf =>
    hmain.trans (div_le_div_of_nonneg_right (hfix f hf) h1L.le)
  refine ⟨hmain, hfixW, fun π hπ => ?_⟩
  have hgreedy : dist V (policyValue M γ hM hγ0 hγ1 π) ≤ 2 * γ / (1 - γ) * dist V W := by
    rcases isEmpty_or_nonempty S with hS | hS
    · rw [Subsingleton.elim V (policyValue M γ hM hγ0 hγ1 π), dist_self]
      exact mul_nonneg (div_nonneg (by linarith) h1γ.le) dist_nonneg
    · exact dist_optimalValue_policyValue_le_of_greedy hM hγ0 hγ1 W π hπ
  have hk : 0 ≤ 2 * γ / (1 - γ) := div_nonneg (by linarith) h1γ.le
  have hA : dist V (policyValue M γ hM hγ0 hγ1 π) ≤
      2 * γ * dist V (F V) / ((1 - γ) * (1 - L * γ)) := by
    calc dist V (policyValue M γ hM hγ0 hγ1 π) ≤ 2 * γ / (1 - γ) * dist V W := hgreedy
      _ ≤ 2 * γ / (1 - γ) * (dist V (F V) / (1 - L * γ)) := mul_le_mul_of_nonneg_left hmain hk
      _ = 2 * γ * dist V (F V) / ((1 - γ) * (1 - L * γ)) := by field_simp
  refine ⟨hA, fun f hf => hA.trans ?_⟩
  rw [div_le_div_iff_of_pos_right (mul_pos h1γ h1L)]
  nlinarith [hfix f hf]

end Cslib.Algorithms.Lean.MarkovDecision
