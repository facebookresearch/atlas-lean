/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Complex.PuncturedDiscLaurent

/-!
# The Laurent expansion of `1 / (z * (1 + z ^ 2))` in the punctured unit disc

On the punctured unit disc, the rational function `1 / (z * (1 + z ^ 2))` is `z⁻¹` plus the
power series with coefficients `(-1) ^ (n + 1)` at the odd powers `z ^ (2 * n + 1)`, and this is
its Laurent series about `0`: every `A : LaurentSeries ℂ` with
`A.ConvergesOnPuncturedUnitDisc` and that sum on the punctured disc has these coefficients. The
second part is where the uniqueness of Laurent coefficients,
`LaurentSeries.ConvergesOnPuncturedUnitDisc.ext_of_tsum_eq`, enters.

## References

* [J. C. Ponce Campuzano, *Complex Analysis* (the section on Laurent series,
  Example 2)][poncecampuzano2019complex]
-/

@[expose] public section

namespace MathlibExt.Analysis.Complex

/-- **Laurent expansion of $1/(z(1+z^2))$ inside the unit circle.** Let
$f(z) = 1/(z(1+z^2))$. For every complex number $z$ with $0 < |z| < 1$, the series
$\sum_{n \ge 0} (-1)^{n+1} z^{2n+1}$ converges with sum $f(z) - 1/z$, so that
$$f(z) = \frac{1}{z} + \sum_{n=0}^{\infty} (-1)^{n+1} z^{2n+1};$$
the only negative power here is $1/z$, and the part with nonnegative powers begins
$-z + z^3 - z^5$. This is the Laurent series of $f$ about $0$ on the punctured disc
$0 < |z| < 1$, and the second part of the statement is the content of that "the": the
coefficients are determined. Every Laurent series $\sum_{n \in \mathbb Z} a_n z^n$ about $0$ with
finitely many negative powers that converges at every $z$ with $0 < |z| < 1$, with sum $f(z)$
there, has $a_{-1} = 1$, $a_{2n+1} = (-1)^{n+1}$ for every $n \ge 0$, and $a_m = 0$ for every
other integer $m$.

Source: [J. C. Ponce Campuzano, *Complex Analysis* (the section on Laurent series,
Example 2)][poncecampuzano2019complex], which derives the expansion there from the geometric
series and calls it the Laurent expansion because such expansions are unique. -/
public theorem_wanted rational_laurent_expansion_inside_unit_circle :
    (∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 →
      HasSum (fun n : ℕ => (-1 : ℂ) ^ (n + 1) * z ^ (2 * n + 1))
        (1 / (z * (1 + z ^ 2)) - z⁻¹)) ∧
    ∀ A : LaurentSeries ℂ, A.ConvergesOnPuncturedUnitDisc →
      (∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → ∑' n : ℤ, A.coeff n * z ^ n = 1 / (z * (1 + z ^ 2))) →
      A.coeff (-1) = 1 ∧ (∀ n : ℕ, A.coeff (2 * n + 1 : ℤ) = (-1) ^ (n + 1)) ∧
        ∀ m : ℤ, m ≠ -1 → (∀ n : ℕ, m ≠ 2 * n + 1) → A.coeff m = 0

end MathlibExt.Analysis.Complex
