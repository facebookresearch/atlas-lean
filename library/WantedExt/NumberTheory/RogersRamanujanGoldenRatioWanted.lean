/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Expand
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
public import WantedExt.NumberTheory.SquaresTriangularRepresentationsWanted

/-!
# Ramanujan's theta functions, the Rogers-Ramanujan continued fraction and the golden ratio

Statements from S. E. Gladun and M. P. Chaudhary, *Connecting Ramanujan's Theta Functions, the
Rogers-Ramanujan Continued Fraction, and the Golden Ratio*, INTEGERS 25 (2025), Article A43.

`ψ(q) = ∑_{n ≥ 0} q^{n(n+1)/2}` and the coefficient
`g(0) = (16ψ⁵(q) - τ(q){τ⁴(q) + 5τ²(q)ρ(q) + 5ρ²(q)}) / (5ψ(q⁵))`, with
`τ(q) = ψ(q) - 5q³ψ(q²⁵)` and `ρ(q) = ψ²(q) - 5qψ²(q⁵)`. Theorem 1 is stated on the imaginary
axis `τ = it`, `t > 0`, where `q = e^{πiτ} = e^{-πt}` and `q' = e^{-π/t}` are real in `(0, 1)`
and every power is a positive real power. Theorem 2 is stated as an identity of integer power
series (`ψ` is `triangularThetaSeries`, `(q^k; q^k)_∞` is `qEulerProduct k`, `q ↦ q^k` is
`PowerSeries.expand k`), with the denominators `5ψ(q⁵)`, `E₅` and `E₂₅` cleared.
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section


/-- **Eta-quotient form of the Gladun–Chaudhary theta coefficient.** In the ring of integer
power series in $q$, let $\psi(q) = \sum_{m \ge 0} q^{m(m+1)/2}$ be the triangular theta series
and $E_k = (q^k; q^k)_\infty$ the Euler products, and set $\tau(q) = \psi(q) - 5q^3\psi(q^{25})$
and $\rho(q) = \psi(q)^2 - 5q\,\psi(q^5)^2$. Then
$$
\bigl(16\psi(q)^5 - \tau(q)\bigl(\tau(q)^4 + 5\tau(q)^2\rho(q) + 5\rho(q)^2\bigr)\bigr)E_5E_{25} =
5\psi(q^5)\bigl(E_5^6 + 20q\,E_1^4E_{25}^2 + 110q^2E_1^3E_{25}^3 + 350q^3E_1^2E_{25}^4 +
600q^4E_1E_{25}^5 + 625q^5E_{25}^6\bigr).
$$

This is Theorem 2 of the source, which writes
$g(0) = \bigl(16\psi(q)^5 - \tau(q)(\tau(q)^4 + 5\tau(q)^2\rho(q) + 5\rho(q)^2)\bigr)/(5\psi(q^5))$
as $E_5^5/E_{25} + 20q\,E_1^4E_{25}/E_5 + 110q^2E_1^3E_{25}^2/E_5 + 350q^3E_1^2E_{25}^3/E_5 +
600q^4E_1E_{25}^4/E_5 + 625q^5E_{25}^5/E_5$, multiplied through by $5\psi(q^5)E_5E_{25}$.

Source: S. E. Gladun and M. P. Chaudhary, *Connecting Ramanujan's Theta Functions, the
Rogers-Ramanujan Continued Fraction, and the Golden Ratio*, INTEGERS 25 (2025), Article A43,
Theorem 2 (`integers-2025-A43-thm-2`). -/
public theorem_wanted rogersRamanujan_theta_coeff_eta_quotient :
    let ψ : ℤ⟦X⟧ := triangularThetaSeries
    let τ : ℤ⟦X⟧ := ψ - 5 * X ^ 3 * expand 25 (by norm_num) ψ
    let ρ : ℤ⟦X⟧ := ψ ^ 2 - 5 * X * expand 5 (by norm_num) ψ ^ 2
    (16 * ψ ^ 5 - τ * (τ ^ 4 + 5 * τ ^ 2 * ρ + 5 * ρ ^ 2)) * qEulerProduct 5 * qEulerProduct 25 =
      5 * expand 5 (by norm_num) ψ *
        (qEulerProduct 5 ^ 6 + qEulerProduct 25 *
          (20 * X * qEulerProduct 1 ^ 4 * qEulerProduct 25 +
            110 * X ^ 2 * qEulerProduct 1 ^ 3 * qEulerProduct 25 ^ 2 +
            350 * X ^ 3 * qEulerProduct 1 ^ 2 * qEulerProduct 25 ^ 3 +
            600 * X ^ 4 * qEulerProduct 1 * qEulerProduct 25 ^ 4 +
            625 * X ^ 5 * qEulerProduct 25 ^ 5))

end

end MetaMathlibExt
