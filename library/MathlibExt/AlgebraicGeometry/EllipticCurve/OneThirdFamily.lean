/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import MathlibExt.AlgebraicGeometry.EllipticCurve.LevelThreeModulus
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# The one-third family

For a prime `p ≥ 5` and a field of characteristic `p`,
`MetaMathlibExt.oneThirdFamily_Δ_isElliptic_j` gives the discriminant
`lam ^ 8 * (lam - 27)` of the Deuring curve with coefficients `lam` and `lam ^ 2`,
its elliptic locus `lam ≠ 0 ∧ lam ≠ 27`, and its j-invariant
`lam * (lam - 24) ^ 3 / (lam - 27)` on that locus.

## Main results

* `MetaMathlibExt.oneThirdFamily_Δ_isElliptic_j` uses the Deuring discriminant and c₄
  identities and cancellation on the elliptic locus to prove these formulas.

Source: Keenan Monks, *On supersingular elliptic curves and hypergeometric functions*,
Involve **5** (2012), no. 1, 99–113,
<https://msp.org/involve/2012/5-1/involve-v5-n1-p11-p.pdf>, §1, equation (1-2), p. 101;
equation (3-1) and discriminant, p. 103; homogeneous equation in the proof of Theorem 1.1,
p. 104.
-/

namespace MetaMathlibExt

@[expose] public section

/-- The discriminant, elliptic locus and j-invariant of the one-third family over a field. -/
private theorem oneThirdFamily_Δ_isElliptic_j_of_field {k : Type*} [Field k] (lam : k) :
    (WeierstrassCurve.deuringCurve lam (lam ^ 2)).Δ = lam ^ 8 * (lam - 27) ∧
    ((WeierstrassCurve.deuringCurve lam (lam ^ 2)).IsElliptic ↔ lam ≠ 0 ∧ lam ≠ 27) ∧
    ∀ [(WeierstrassCurve.deuringCurve lam (lam ^ 2)).IsElliptic],
      (WeierstrassCurve.deuringCurve lam (lam ^ 2)).j = lam * (lam - 24) ^ 3 / (lam - 27) := by
  have hΔ : (WeierstrassCurve.deuringCurve lam (lam ^ 2)).Δ =
      lam ^ 8 * (lam - 27) := by
    rw [WeierstrassCurve.deuringCurve_Δ]
    ring
  have hEll : (WeierstrassCurve.deuringCurve lam (lam ^ 2)).IsElliptic ↔
      lam ≠ 0 ∧ lam ≠ 27 := by
    simp [WeierstrassCurve.isElliptic_iff, hΔ, isUnit_iff_ne_zero, sub_eq_zero]
  refine ⟨hΔ, hEll, ?_⟩
  intro inst
  obtain ⟨h0, h27⟩ := hEll.mp inst
  rw [WeierstrassCurve.j_eq, hΔ, WeierstrassCurve.deuringCurve_c₄]
  field_simp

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
p. 104.

The hypotheses that `p` is prime, that `5 ≤ p` and `[CharP k p]` follow the source, which works
in characteristic `p ≥ 5`; the proof uses none of them. -/
public theorem oneThirdFamily_Δ_isElliptic_j {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] (lam : k) :
    (WeierstrassCurve.deuringCurve lam (lam ^ 2)).Δ = lam ^ 8 * (lam - 27) ∧
    ((WeierstrassCurve.deuringCurve lam (lam ^ 2)).IsElliptic ↔ lam ≠ 0 ∧ lam ≠ 27) ∧
    ∀ [inst : (WeierstrassCurve.deuringCurve lam (lam ^ 2)).IsElliptic],
      (WeierstrassCurve.deuringCurve lam (lam ^ 2)).j = lam * (lam - 24) ^ 3 / (lam - 27)
    := oneThirdFamily_Δ_isElliptic_j_of_field lam

end

end MetaMathlibExt
