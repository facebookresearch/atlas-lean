/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.AlgebraicGeometry.EllipticCurve.DivisionPolynomialZSMul

/-!
# Division-polynomial values at a multiple of the point

For an elliptic curve given by a Weierstrass equation over a field and an affine point `R` of it,
`W_R(n)` is the value at `R` of the `n`-th division polynomial, the last entry of the triple
`WeierstrassCurve.smulEval`. This module states the identity
$W_P(nl) = W_{[l]P}(n)\,W_P(l)^{n^2}$ for all integers `n`, when neither `P` nor `[l]P` is the
identity or a point of order `2` or `3`.

## References

* K. E. Lauter and K. E. Stange, [*The Elliptic Curve Discrete Logarithm Problem and Equivalent
  Hard Problems for Elliptic Divisibility Sequences*](https://doi.org/10.1007/978-3-642-04159-4_20),
  SAC 2008, LNCS 5381 (2009), §2, Theorem 3 (p. 312) and the proof of Theorem 6 (p. 314)
  (not read; unverified).
-/

@[expose] public section

namespace WantedExt.ComputerScience.EllipticDivisibilitySequences

open WeierstrassCurve

/-- **Division-polynomial values at a multiple of the point.** Let `W` be an elliptic curve over
a field `K`, given by a Weierstrass equation. For an affine point $R = (x, y)$ of `W` and an
integer $n$, write $W_R(n) = \psi_n(R)$ for the value at $R$ of the $n$-th division polynomial of
that equation, the last entry of the triple `smulEval W x y n`. Let $P = (x_1, y_1)$ be an affine
point and $l$ an integer such that $[l]P$ is the affine point $(x_2, y_2)$, so that neither $P$ nor
$[l]P$ is the identity, and suppose that neither $P$ nor $[l]P$ has order $2$ or $3$. Then
$W_P(nl) = W_{[l]P}(n)\,W_P(l)^{n^2}$ for every integer $n$.

Source: K. E. Lauter and K. E. Stange, [*The Elliptic Curve Discrete Logarithm Problem and
Equivalent Hard Problems for Elliptic Divisibility
Sequences*](https://doi.org/10.1007/978-3-642-04159-4_20), SAC 2008, LNCS 5381 (2009), §2,
Theorem 3, equation (2) for a $1\times1$ matrix $T=(l)$ (p. 312), written out in this form in the
rank-one proof of Theorem 6 (p. 314); Definition 2 (p. 312) for the conditions on the points
(not read; unverified). The chapter credits Theorem 3 to Stange's earlier work and refers there
for its proof (not read; unverified). -/
theorem_wanted divisionPolynomial_eval_mul {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂) (l : ℤ)
    (hl : l • Affine.Point.some x₁ y₁ h₁ = Affine.Point.some x₂ y₂ h₂)
    (hP : orderOf (Multiplicative.ofAdd (Affine.Point.some x₁ y₁ h₁)) ≠ 2 ∧
      orderOf (Multiplicative.ofAdd (Affine.Point.some x₁ y₁ h₁)) ≠ 3)
    (hlP : orderOf (Multiplicative.ofAdd (Affine.Point.some x₂ y₂ h₂)) ≠ 2 ∧
      orderOf (Multiplicative.ofAdd (Affine.Point.some x₂ y₂ h₂)) ≠ 3)
    (n : ℤ) :
    W.smulEval x₁ y₁ (n * l) 2 = W.smulEval x₂ y₂ n 2 * W.smulEval x₁ y₁ l 2 ^ (n.natAbs ^ 2)

end WantedExt.ComputerScience.EllipticDivisibilitySequences
