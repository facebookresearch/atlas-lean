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
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Topology.Algebra.Polynomial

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
`sup_z |Pₙ(z) - f(z)| → 0`, with the supremum over the whole plane. It is equivalent to Mathlib's
`TendstoUniformly (fun n z => (P n).eval z) f atTop`, as the tests prove in both directions.
A constant polynomial is `Polynomial.C c`, and it may be `0`.

Related results on `main`, in `MathlibExt.Analysis.Approximation.BoundedDegreeLimits`:
`Polynomial.exists_polynomial_of_uniformLimit_degree_le`, uniform limits on the real unit
interval of complex polynomials keep a common degree bound `d`, and
`Polynomial.tendsto_natDegree_atTop_of_nonpolynomial_uniformLimit`, a uniform approximation of a
non-polynomial there needs unbounded degrees. Here the convergence is on all of `ℂ`, and no degree
bound is assumed.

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

/-- If `supNormOn (g n) univ → 0`, then `g n z → 0` for every `z`. -/
private theorem tendsto_apply_of_tendsto_supNormOn {g : ℕ → ℂ → ℂ}
    (h : Tendsto (fun n => supNormOn (g n) Set.univ) atTop (𝓝 0)) (z : ℂ) :
    Tendsto (fun n => g n z) atTop (𝓝 0) := by
  have hle : ∀ n, ENNReal.ofReal ‖g n z‖ ≤ supNormOn (g n) Set.univ := fun n =>
    le_iSup (fun x : (Set.univ : Set ℂ) => ENNReal.ofReal ‖g n x‖) ⟨z, Set.mem_univ z⟩
  have h1 : Tendsto (fun n => ENNReal.ofReal ‖g n z‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) hle
  have h2 : Tendsto (fun n => ‖g n z‖) atTop (𝓝 0) := by
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simpa [Function.comp_def, ENNReal.toReal_ofReal (norm_nonneg _)] using h3
  exact tendsto_zero_iff_norm_tendsto_zero.2 h2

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
  -- Eventually every value of `Pₙ - f` has norm less than `1/2`.
  have hev : ∀ᶠ n in atTop, supNormOn (fun z => (P n).eval z - f z) Set.univ <
      ENNReal.ofReal (1 / 2) :=
    (tendsto_order.1 h).2 _ (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hhalf : ∀ n ≥ N, ∀ z, ‖(P n).eval z - f z‖ < 1 / 2 := by
    intro n hn z
    have hle : ENNReal.ofReal ‖(P n).eval z - f z‖ ≤
        supNormOn (fun z => (P n).eval z - f z) Set.univ :=
      le_iSup (fun x : (Set.univ : Set ℂ) => ENNReal.ofReal ‖(P n).eval (x : ℂ) - f x‖)
        ⟨z, Set.mem_univ z⟩
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 (hle.trans_lt (hN n hn))
  -- Hence any two of them differ by a polynomial bounded by `1`, which is constant.
  have hconst : ∀ n ≥ N, ∀ m ≥ N, P n - P m = C ((P n - P m).coeff 0) := by
    intro n hn m hm
    refine eq_C_coeff_zero_of_norm_lt_one fun z => ?_
    rw [eval_sub]
    calc ‖(P n).eval z - (P m).eval z‖
        = ‖((P n).eval z - f z) - ((P m).eval z - f z)‖ := by ring_nf
      _ ≤ ‖(P n).eval z - f z‖ + ‖(P m).eval z - f z‖ := norm_sub_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add (hhalf n hn z) (hhalf m hm z)
      _ = 1 := by norm_num
  refine ⟨N, fun n hn m hm => ⟨_, hconst n hn m hm⟩, fun z => ?_⟩
  -- For `n ≥ N`, `Pₙ(z) = P_N(z) + (Pₙ(0) - P_N(0))`; let `n → ∞`.
  have hrep : ∀ n ≥ N, (P n).eval z = (P N).eval z + ((P n).eval 0 - (P N).eval 0) := by
    intro n hn
    have h1 := congrArg (eval z) (hconst n hn N le_rfl)
    have h0 := congrArg (eval 0) (hconst n hn N le_rfl)
    simp only [eval_sub, eval_C] at h1 h0
    linear_combination h1 - h0
  have hz : Tendsto (fun n => (P n).eval z) atTop (𝓝 (f z)) := by
    have := tendsto_apply_of_tendsto_supNormOn h z
    simpa using this.add_const (f z)
  have h0 : Tendsto (fun n => (P N).eval z + ((P n).eval 0 - (P N).eval 0)) atTop
      (𝓝 ((P N).eval z + (f 0 - (P N).eval 0))) := by
    have := tendsto_apply_of_tendsto_supNormOn h 0
    have h0' : Tendsto (fun n => (P n).eval 0) atTop (𝓝 (f 0)) := by
      simpa using this.add_const (f 0)
    exact tendsto_const_nhds.add (h0'.sub_const _)
  exact tendsto_nhds_unique hz (h0.congr' (eventually_atTop.2 ⟨N, fun n hn => (hrep n hn).symm⟩))

end MathlibExt.Analysis.Complex.PolynomialUniformLimit
