/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Normed.Series.UniformNormConvergence
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Uniformly absolutely convergent products of complex functions

For functions `g j : X → ℂ`, `j ≥ 1`, on an arbitrary set, the product `∏ (1 + g j)` converges
uniformly absolutely when the partial products `∏_{j ≤ N} (1 + ‖g j‖)` converge uniformly. Then
the partial products `∏_{j ≤ N} (1 + g j)` converge uniformly as well; their limit may vanish.

## Main results

* `exists_tendstoUniformlyOn_prod_one_add`: if `∏_{j=1}^N (1 + ‖g j x‖)` converges uniformly on
  a set `S` as `N → ∞`, then `∏_{j=1}^N (1 + g j x)` converges uniformly on `S` to some function.
* `exists_tendsto_supNormOn_prod_one_add_sub`: the same statement with uniform convergence
  measured by the supremum errors `supNormOn`.

## Implementation notes

For `n ≤ m` the partial products satisfy `‖P_m(x) - P_n(x)‖ ≤ Q_m(x) - Q_n(x)`, where `P_N` and
`Q_N` are the partial products of `1 + g j` and of `1 + ‖g j‖`: the factor `P_n(x)` comes out of
the difference, and `‖∏ (1 + a j) - 1‖ ≤ ∏ (1 + ‖a j‖) - 1` for a finite product. The partial
products `Q_N` converge uniformly, so they are uniformly Cauchy, and by this estimate so are the
`P_N`; the limit exists by
`UniformApproximation.exists_uniformLimit_iff_tendsto_supNormOn_sub`. Uniform convergence on `S`
is Mathlib's `TendstoUniformlyOn`, which
`UniformApproximation.tendstoUniformlyOn_iff_tendsto_supNormOn_sub` identifies with convergence
of the supremum errors; the second theorem follows from the first through it.

## References

* [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§8.1)][lebl2026gcca]
-/

open Filter Topology

public section

/-- For a finite product, `‖∏ (1 + a j) - 1‖ ≤ ∏ (1 + ‖a j‖) - 1`. -/
private theorem norm_prod_one_add_sub_one_le_prod (t : Finset ℕ) (a : ℕ → ℂ) :
    ‖∏ j ∈ t, (1 + a j) - 1‖ ≤ ∏ j ∈ t, (1 + ‖a j‖) - 1 := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      show (1 + a i) * ∏ j ∈ t, (1 + a j) - 1 =
        (∏ j ∈ t, (1 + a j) - 1) + a i * ∏ j ∈ t, (1 + a j) by ring]
    have hprod : ‖∏ j ∈ t, (1 + a j)‖ ≤ ∏ j ∈ t, (1 + ‖a j‖) :=
      (Finset.norm_prod_le _ _).trans
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => norm_add_le_of_le
          norm_one.le le_rfl)
    calc ‖(∏ j ∈ t, (1 + a j) - 1) + a i * ∏ j ∈ t, (1 + a j)‖
        ≤ (∏ j ∈ t, (1 + ‖a j‖) - 1) + ‖a i‖ * ∏ j ∈ t, (1 + ‖a j‖) := by
          refine (norm_add_le _ _).trans (add_le_add ih ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = (1 + ‖a i‖) * ∏ j ∈ t, (1 + ‖a j‖) - 1 := by ring

/-- **Uniformly absolutely convergent products converge uniformly.** Let $S$ be a subset of a set
$X$ and let $g_j : X \to \mathbb{C}$ for $j \ge 1$. If the partial products
$\prod_{j=1}^N (1 + |g_j(x)|)$ converge uniformly on $S$ as $N \to \infty$ to a real-valued
function, then the partial products $\prod_{j=1}^N (1 + g_j(x))$ converge uniformly on $S$ to
some function $F : X \to \mathbb{C}$. The limit $F$ may vanish.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§8.1,
Definition 8.1.6 and Proposition 8.1.8, p. 198)][lebl2026gcca]; the proof, posed there as
Exercise 8.1.2, is derived here. -/
theorem exists_tendstoUniformlyOn_prod_one_add {X : Type*} {S : Set X} {g : ℕ → X → ℂ}
    {Q : X → ℝ}
    (h : TendstoUniformlyOn (fun N x => ∏ j ∈ Finset.Icc 1 N, (1 + ‖g j x‖)) Q atTop S) :
    ∃ F : X → ℂ, TendstoUniformlyOn (fun N x => ∏ j ∈ Finset.Icc 1 N, (1 + g j x)) F atTop S := by
  have hIcc (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
    simpa using Finset.Icc_add_one_left_eq_Ioc 0 N
  -- The tail estimate: `‖P_m - P_n‖ ≤ Q_m - Q_n` for `n ≤ m`.
  have key : ∀ x n m, n ≤ m →
      ‖∏ j ∈ Finset.Icc 1 m, (1 + g j x) - ∏ j ∈ Finset.Icc 1 n, (1 + g j x)‖ ≤
        ∏ j ∈ Finset.Icc 1 m, (1 + ‖g j x‖) - ∏ j ∈ Finset.Icc 1 n, (1 + ‖g j x‖) := by
    intro x n m hnm
    have hC : ∏ j ∈ Finset.Icc 1 m, (1 + g j x) =
        (∏ j ∈ Finset.Icc 1 n, (1 + g j x)) * ∏ j ∈ Finset.Ioc n m, (1 + g j x) := by
      rw [hIcc, hIcc, Finset.prod_Ioc_consecutive _ (Nat.zero_le n) hnm]
    have hR : ∏ j ∈ Finset.Icc 1 m, (1 + ‖g j x‖) =
        (∏ j ∈ Finset.Icc 1 n, (1 + ‖g j x‖)) * ∏ j ∈ Finset.Ioc n m, (1 + ‖g j x‖) := by
      rw [hIcc, hIcc, Finset.prod_Ioc_consecutive _ (Nat.zero_le n) hnm]
    have hA : ‖∏ j ∈ Finset.Icc 1 n, (1 + g j x)‖ ≤ ∏ j ∈ Finset.Icc 1 n, (1 + ‖g j x‖) :=
      (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        fun j _ => norm_add_le_of_le norm_one.le le_rfl)
    rw [hC, hR]
    calc ‖(∏ j ∈ Finset.Icc 1 n, (1 + g j x)) * ∏ j ∈ Finset.Ioc n m, (1 + g j x) -
          ∏ j ∈ Finset.Icc 1 n, (1 + g j x)‖
        = ‖∏ j ∈ Finset.Icc 1 n, (1 + g j x)‖ * ‖∏ j ∈ Finset.Ioc n m, (1 + g j x) - 1‖ := by
          rw [← norm_mul, mul_sub, mul_one]
      _ ≤ (∏ j ∈ Finset.Icc 1 n, (1 + ‖g j x‖)) * (∏ j ∈ Finset.Ioc n m, (1 + ‖g j x‖) - 1) :=
          mul_le_mul hA (norm_prod_one_add_sub_one_le_prod _ _) (norm_nonneg _)
            (Finset.prod_nonneg fun j _ => by positivity)
      _ = (∏ j ∈ Finset.Icc 1 n, (1 + ‖g j x‖)) * ∏ j ∈ Finset.Ioc n m, (1 + ‖g j x‖) -
          ∏ j ∈ Finset.Icc 1 n, (1 + ‖g j x‖) := by ring
  have hdist : ∀ x n m, dist (∏ j ∈ Finset.Icc 1 m, (1 + g j x))
      (∏ j ∈ Finset.Icc 1 n, (1 + g j x)) ≤ dist (∏ j ∈ Finset.Icc 1 m, (1 + ‖g j x‖))
        (∏ j ∈ Finset.Icc 1 n, (1 + ‖g j x‖)) := by
    intro x n m
    rw [dist_eq_norm, Real.dist_eq]
    rcases le_total n m with hnm | hmn
    · exact (key x n m hnm).trans (le_abs_self _)
    · rw [norm_sub_rev, abs_sub_comm]
      exact (key x m n hmn).trans (le_abs_self _)
  have hcauchy : UniformCauchySeqOn (fun N x => ∏ j ∈ Finset.Icc 1 N, (1 + g j x)) atTop S := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 h.uniformCauchySeqOn ε hε
    exact ⟨N, fun m hm n hn x hx => (hdist x n m).trans_lt (hN m hm n hn x hx)⟩
  exact (UniformApproximation.exists_uniformLimit_iff_tendsto_supNormOn_sub
    (F := fun N x => ∏ j ∈ Finset.Icc 1 N, (1 + g j x)) (S := S)).2
    ((UniformApproximation.uniformCauchySeqOn_iff_tendsto_supNormOn_sub
      (F := fun N x => ∏ j ∈ Finset.Icc 1 N, (1 + g j x)) (S := S)).1 hcauchy)

/-- **Uniformly absolutely convergent products converge uniformly, in supremum errors.** Let $S$
be a subset of a set $X$, let $g_j : X \to \mathbb{C}$ for $j \ge 1$ and let $Q : X \to
\mathbb{R}$. If $\sup_{x \in S} \bigl|\prod_{j=1}^N (1 + |g_j(x)|) - Q(x)\bigr| \to 0$ as
$N \to \infty$, then some function $F : X \to \mathbb{C}$ satisfies
$\sup_{x \in S} \bigl|\prod_{j=1}^N (1 + g_j(x)) - F(x)\bigr| \to 0$. The suprema are taken in
$[0, \infty]$, and the limit $F$ may vanish.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§8.1,
Definition 8.1.6 and Proposition 8.1.8, p. 198)][lebl2026gcca]; the proof, posed there as
Exercise 8.1.2, is derived here. -/
theorem exists_tendsto_supNormOn_prod_one_add_sub {X : Type*} {S : Set X} {g : ℕ → X → ℂ}
    {Q : X → ℝ}
    (h : Tendsto (fun N => supNormOn ((fun x => ∏ j ∈ Finset.Icc 1 N, (1 + ‖g j x‖)) - Q) S)
      atTop (𝓝 0)) :
    ∃ F : X → ℂ, Tendsto
      (fun N => supNormOn ((fun x => ∏ j ∈ Finset.Icc 1 N, (1 + g j x)) - F) S) atTop (𝓝 0) :=
  (exists_tendstoUniformlyOn_prod_one_add
    (UniformApproximation.tendstoUniformlyOn_iff_tendsto_supNormOn_sub.2 h)).imp
    fun _ hF => UniformApproximation.tendstoUniformlyOn_iff_tendsto_supNormOn_sub.1 hF
