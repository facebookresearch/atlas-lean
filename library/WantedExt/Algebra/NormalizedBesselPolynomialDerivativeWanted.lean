/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Data.Nat.Factorial.Basic

public section

open scoped BigOperators

namespace WantedExt.Algebra.NormalizedBesselPolynomialDerivativeWanted

/-- **Derivative identity for normalized Bessel polynomials.** For each integer $s \ge 0$, let
$q_s(u)=\sum_{r=0}^{s}\frac{2^r s!\,(2s-r)!}{(2s)!\,(s-r)!\,r!}\,u^r$.
For every integer $n \ge 1$ and every real $u$, the derivative satisfies
$q_n'(u)=q_n(u)-\frac{u}{2n-1}q_{n-1}(u)$.

Source: Christian Berg and Christophe Vignat, *Linearization coefficients of Bessel polynomials
and properties of Student $t$-distributions* (2008); arXiv:math/0506458v1, (1)–(2), p. 1,
and §3.1, (14), p. 5. -/
theorem_wanted hasDerivAt_normalizedBesselPolynomial (n : ℕ) (hn : 1 ≤ n) (u : ℝ) :
    let q (s : ℕ) : Polynomial ℝ :=
      ∑ r ∈ Finset.range (s + 1),
        Polynomial.monomial r
          ((2 : ℝ) ^ r * (s.factorial : ℝ) * ((2 * s - r).factorial : ℝ) /
            (((2 * s).factorial : ℝ) * ((s - r).factorial : ℝ) * (r.factorial : ℝ)))
    HasDerivAt (fun x : ℝ => (q n).eval x)
      ((q n).eval u - (u / (2 * (n : ℝ) - 1)) * (q (n - 1)).eval u) u

end WantedExt.Algebra.NormalizedBesselPolynomialDerivativeWanted
