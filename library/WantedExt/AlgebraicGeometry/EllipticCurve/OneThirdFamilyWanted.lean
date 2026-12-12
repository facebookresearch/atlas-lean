/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.EllipticCurve.LevelThreeModulus
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

namespace MetaMathlibExt

@[expose] public section

/-- **Smooth locus and j-invariant of the one-third family.** Let $p \ge 5$ be prime and $k$ a
field of characteristic $p$. For $\lambda \in k$, the curve $E_{1/3}(\lambda)$ with projective
Weierstrass equation $wy^2 + \lambda wxy + \lambda^2 w^2y - x^3 = 0$ is the homogenization in $w$
of the affine Deuring curve $y^2 + \lambda xy + \lambda^2 y = x^3$, that is,
`WeierstrassCurve.deuringCurve λ (λ ^ 2)`, with origin $[w:x:y] = [0:0:1]$. Its discriminant is
$\lambda^8(\lambda - 27)$, so it is elliptic exactly for $\lambda \notin \{0, 27\}$, and on that
locus its $j$-invariant is $\lambda(\lambda - 24)^3/(\lambda - 27)$.

Source: Keenan Monks, *On supersingular elliptic curves and hypergeometric functions*,
Involve **5** (2012), no. 1, 99–113,
<https://msp.org/involve/2012/5-1/involve-v5-n1-p11-p.pdf>, §1, equation (1-2), p. 101;
equation (3-1) and discriminant, p. 103; homogeneous equation in the proof of Theorem 1.1,
p. 104. -/
public theorem_wanted oneThirdFamily_Δ_isElliptic_j {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] (lam : k) :
    (WeierstrassCurve.deuringCurve lam (lam ^ 2)).Δ = lam ^ 8 * (lam - 27) ∧
    ((WeierstrassCurve.deuringCurve lam (lam ^ 2)).IsElliptic ↔ lam ≠ 0 ∧ lam ≠ 27) ∧
    ∀ [inst : (WeierstrassCurve.deuringCurve lam (lam ^ 2)).IsElliptic],
      (WeierstrassCurve.deuringCurve lam (lam ^ 2)).j = lam * (lam - 24) ^ 3 / (lam - 27)

end

end MetaMathlibExt
