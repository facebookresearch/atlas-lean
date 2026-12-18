/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Normed.Series.NormalConvergence
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
import MathlibExt.Analysis.Normed.Series.UniformNormConvergence
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Globally uniform polynomial limits on the complex plane

If complex polynomials `Pₙ` converge uniformly on the whole complex plane, then from some index
on any two of them differ by a constant, so the limit is a polynomial plus a constant.

## Main results

* `exists_sub_eq_C_of_tendsto_supNormOn`: if `supNormOn (Pₙ - f) univ → 0`, then there is `N`
  with `Pₙ - Pₘ` constant for all `n, m ≥ N`, and `f = P_N + (f 0 - P_N 0)`.

## Implementation notes

Uniform convergence on `ℂ` is stated with `main`'s extended supremum norm `supNormOn`, valued in
`[0, ∞]`: `supNormOn (fun z => (P n).eval z - f z) Set.univ → 0` says that
`sup_z |Pₙ(z) - f(z)| → 0`, with the supremum over the whole plane. By `main`'s
`UniformApproximation.tendstoUniformlyOn_iff_tendsto_supNormOn_sub` it is equivalent to Mathlib's
`TendstoUniformlyOn (fun n z => (P n).eval z) f atTop Set.univ`, and the proof goes through it.
A constant polynomial is `Polynomial.C c`, and it may be `0`.

Related results on `main`:
* `Polynomial.eventually_eq_add_C_of_uniform_polynomial_limit` and
  `Polynomial.uniform_polynomial_limit_iff_eqOn_unbounded`
  (`MathlibExt.Analysis.Approximation.UnboundedPolynomialLimits`) are the analogue for real
  polynomials converging uniformly on an unbounded subset of `ℝ`. They do not apply to complex
  polynomials on `ℂ`; deriving the theorem here from them would need real and imaginary
  parts on the real axis and a vanishing argument, longer than the direct proof, and their lemma
  on bounded polynomials is private.
* `Polynomial.exists_polynomial_of_uniformLimit_degree_le` and
  `Polynomial.tendsto_natDegree_atTop_of_nonpolynomial_uniformLimit`
  (`MathlibExt.Analysis.Approximation.BoundedDegreeLimits`) treat uniform limits on the real unit
  interval of complex polynomials with a common degree bound. Here the convergence is on all of
  `ℂ`, and no degree bound is assumed.

## References

* [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*
  (§9.1, Exercise 9.1.4)][lebl2026gcca]
-/

@[expose] public section

set_option autoImplicit false

open Filter Polynomial Topology
open scoped ENNReal

namespace MathlibExt.Analysis.Complex.PolynomialUniformLimit

/-- A complex polynomial whose values all have norm less than `1` is constant. -/
private theorem eq_C_coeff_zero_of_norm_lt_one {Q : ℂ[X]} (hQ : ∀ z : ℂ, ‖Q.eval z‖ < 1) :
    Q = C (Q.coeff 0) := by
  refine eq_C_of_degree_le_zero (not_lt.1 fun hdeg => ?_)
  have h := Q.tendsto_norm_atTop hdeg (tendsto_norm_cobounded_atTop (E := ℂ))
  obtain ⟨z, hz⟩ := (h.eventually_ge_atTop 1).exists
  exact (hQ z).not_ge hz

/-- **Globally uniform polynomial limits on the complex plane.** Let $(P_n)_{n \in \mathbb{N}}$
be complex polynomials and $f : \mathbb{C} \to \mathbb{C}$, and suppose that $P_n \to f$
uniformly on all of $\mathbb{C}$:

$$\sup_{z \in \mathbb{C}} |P_n(z) - f(z)| \to 0 \qquad (n \to \infty),$$

with the supremum taken in $[0, \infty]$. Then from some index $N$ on, any two of the
polynomials differ by a constant: $P_n - P_m$ is a constant polynomial whenever $n \ge N$ and
$m \ge N$. Moreover $f(z) = P_N(z) + (f(0) - P_N(0))$ for every $z \in \mathbb{C}$, so the limit
is $P_N$ plus a constant. The polynomials themselves need not be eventually equal.

Source: derived here, for [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex
Field* (§9.1, Exercise 9.1.4)][lebl2026gcca]. -/
theorem exists_sub_eq_C_of_tendsto_supNormOn {P : ℕ → ℂ[X]} {f : ℂ → ℂ}
    (h : Tendsto (fun n => supNormOn (fun z => (P n).eval z - f z) Set.univ) atTop (𝓝 0)) :
    ∃ N, (∀ n ≥ N, ∀ m ≥ N, ∃ c : ℂ, P n - P m = C c) ∧
      ∀ z, f z = (P N).eval z + (f 0 - (P N).eval 0) := by
  have hu : TendstoUniformlyOn (fun n z => (P n).eval z) f atTop Set.univ :=
    UniformApproximation.tendstoUniformlyOn_iff_tendsto_supNormOn_sub.2 h
  -- Eventually every value of `Pₙ` is within `1/2` of `f`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hu (1 / 2) (by norm_num))
  -- Hence any two of them differ by a polynomial bounded by `1`, which is constant.
  have hconst : ∀ n ≥ N, ∀ m ≥ N, P n - P m = C ((P n - P m).coeff 0) := by
    intro n hn m hm
    refine eq_C_coeff_zero_of_norm_lt_one fun z => ?_
    have h1 := hN n hn z (Set.mem_univ z)
    have h2 := hN m hm z (Set.mem_univ z)
    rw [eval_sub, ← dist_eq_norm]
    calc dist ((P n).eval z) ((P m).eval z)
        ≤ dist (f z) ((P n).eval z) + dist (f z) ((P m).eval z) := dist_triangle_left _ _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
      _ = 1 := by norm_num
  refine ⟨N, fun n hn m hm => ⟨_, hconst n hn m hm⟩, fun z => ?_⟩
  -- For `n ≥ N`, `Pₙ(z) = P_N(z) + (Pₙ(0) - P_N(0))`; let `n → ∞`.
  have hrep : ∀ n ≥ N, (P n).eval z = (P N).eval z + ((P n).eval 0 - (P N).eval 0) := by
    intro n hn
    have h1 := congrArg (eval z) (hconst n hn N le_rfl)
    have h0 := congrArg (eval 0) (hconst n hn N le_rfl)
    simp only [eval_sub, eval_C] at h1 h0
    linear_combination h1 - h0
  have h0 : Tendsto (fun n => (P N).eval z + ((P n).eval 0 - (P N).eval 0)) atTop
      (𝓝 ((P N).eval z + (f 0 - (P N).eval 0))) :=
    tendsto_const_nhds.add ((hu.tendsto_at (Set.mem_univ 0)).sub_const _)
  exact tendsto_nhds_unique (hu.tendsto_at (Set.mem_univ z))
    (h0.congr' (eventually_atTop.2 ⟨N, fun n hn => (hrep n hn).symm⟩))

end MathlibExt.Analysis.Complex.PolynomialUniformLimit
