/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import MathlibExt.Analysis.Series.RiemannRearrangement

/-!
# Frobenius solutions to the right of zero

For `P y'' + Q y' + R y = 0` we distinguish the regular singular point condition on the
coefficients from the series representation of a solution. The indicial equation at a
regular singular point is `(indicialPolynomial P Q R).IsRoot r`.
-/

@[expose] public section

namespace MathlibExt.Analysis.ODE.PositiveSideFrobenius

open Filter Polynomial
open scoped Topology
open MathlibExt.Analysis.Series.RiemannRearrangementWanted (OrderedHasSum)

/-- **Regular singular point at zero in the polynomial convention.** The leading real
polynomial `P` is nonzero but vanishes at zero, and both `x Q(x) / P(x)` and `x² R(x) / P(x)`
have finite two-sided limits there. This permits removable singularities of both normalized
coefficients.

Source: [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(6th ed., version 6.11, §7.3.2, pp. 345–347, definition of a regular singular
point)][leblDiffyQsV611]. -/
def IsRegularSingular (P Q R : ℝ[X]) : Prop :=
  P ≠ 0 ∧ P.eval 0 = 0 ∧
    (∃ b : ℝ, Tendsto (fun x ↦ x * Q.eval x / P.eval x) (𝓝[≠] 0) (𝓝 b)) ∧
    (∃ c : ℝ, Tendsto (fun x ↦ x ^ 2 * R.eval x / P.eval x) (𝓝[≠] 0) (𝓝 c))

/-- **Indicial polynomial at zero.** For real polynomials `P`, `Q`, `R`, take the coefficients
of `P`, `X Q`, `X² R` at `m = P.natTrailingDegree` as the multipliers of `r(r-1)`, `r`, `1`.
At a regular singular point this gives the coefficient at exponent `r + m - 2` after removing
the nonzero leading series coefficient, before specializing `r`. Its complex roots are the
indicial roots. The formula is defined for all triples, with no such interpretation required
outside the regular singular case.

Source: [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(6th ed., version 6.11, §7.3.2, pp. 345–347, equation (7.3) and terminology following
Theorem 7.3.1)][leblDiffyQsV611]. -/
noncomputable def indicialPolynomial (P Q R : ℝ[X]) : ℂ[X] :=
  let m := P.natTrailingDegree
  C (P.coeff m : ℂ) * X * (X - 1) + C ((X * Q).coeff m : ℂ) * X + C ((X ^ 2 * R).coeff m : ℂ)

/-- **Positive-side Frobenius solution.** For real polynomials `P`, `Q`, `R` with `P ≠ 0`,
a function `y : ℝ → ℂ` is a Frobenius solution with exponent `r : ℂ` precisely when, for some
`ε > 0`, it is not identically zero on `(0, ε)` and there satisfies both
`P(x) y''(x) + Q(x) y'(x) + R(x) y(x) = 0` and `y(x) = x^r ∑ₖ aₖ x^k`.
Both derivatives must exist in the real variable. The coefficients are complex, `a₀ ≠ 0`,
and the series converges in increasing order, componentwise, for `|x| < ε`. On `x > 0`
the principal power is `exp (r log x)` with the real logarithm.

Source: [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(6th ed., version 6.11, §7.3.1, pp. 342–343; §7.3.2, pp. 345–347, equation (7.3) and
items (i), (ii), (vi))][leblDiffyQsV611]. -/
def IsFrobeniusSolution (P Q R : ℝ[X]) (r : ℂ) (y : ℝ → ℂ) : Prop :=
  P ≠ 0 ∧ ∃ (a : ℕ → ℂ) (s : ℝ → ℂ), a 0 ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧
    (∃ x ∈ Set.Ioo 0 ε, y x ≠ 0) ∧
    (∀ x : ℝ, |x| < ε →
      OrderedHasSum (fun k ↦ (a k * (x : ℂ) ^ k).re) (s x).re ∧
      OrderedHasSum (fun k ↦ (a k * (x : ℂ) ^ k).im) (s x).im) ∧
    ∀ x ∈ Set.Ioo 0 ε, y x = (x : ℂ) ^ r * s x ∧
      DifferentiableAt ℝ y x ∧ DifferentiableAt ℝ (deriv y) x ∧
      Complex.ofReal (P.eval x) * deriv (deriv y) x + Complex.ofReal (Q.eval x) * deriv y x +
        Complex.ofReal (R.eval x) * y x = 0

end MathlibExt.Analysis.ODE.PositiveSideFrobenius
