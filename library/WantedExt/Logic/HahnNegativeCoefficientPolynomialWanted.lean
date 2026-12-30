/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.RingTheory.HahnSeries.Basic

@[expose] public section

namespace WantedExt.Logic.HahnNegativeCoefficientPolynomialWanted

/-- **Polynomial from the nonpositive integer-indexed Hahn coefficients.** Let $k$ be a field,
let $\Gamma$ be an abelian group with a translation-invariant total order, and fix
$\gamma > 0$ in $\Gamma$. For a Hahn series $a = \sum_q c_q t^q$ in $k((t^\Gamma))$,
the polynomial $p_a(X) = \sum_{n \ge 0} c_{-n\gamma} X^n$ in $k[X]$ is the polynomial
whose $n$-th coefficient is $c_{-n\gamma}$ for every nonnegative integer $n$, where
$-n\gamma$ is an integer multiple in $\Gamma$. Only finitely many of these coefficients
are nonzero, since the support of $a$ is well ordered.

Source: K. Kartas, "Valued fields with a total residue map", Journal of Mathematical Logic
24(3) (2024), article 2450005, doi:10.1142/S0219061324500053; arXiv:2203.02374v2,
Definition 2.1.2, p. 9. -/
public def_wanted hahn_negative_coefficient_polynomial {k Γ : Type*} [Field k]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (a : HahnSeries Γ k) (γ : Γ) (hγ : 0 < γ) :
    { p : Polynomial k // ∀ n : ℕ, p.coeff n = a.coeff (-(n • γ)) }

end WantedExt.Logic.HahnNegativeCoefficientPolynomialWanted
