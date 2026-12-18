/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SquareZeroCoefficientQuotientRouteCongruence

/-!
# Original ring-route ideal discrepancies retain actual quotient-unit action

Congruent original coefficient routes have the same native quotient-unit
map. Their original ideal difference is equivariant for this actual
action, retaining coefficient derivations and native unit lifts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS

namespace MathlibExt.UnitExtensionCoefficients

open MathlibExt.SquareZeroBoundary

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **Original ring-route differences give an actual additive ideal coefficient.**
Fix arbitrary original ring routes \(u,v:R\to S\), actual two-sided
ideals \(I,J\), and the displayed original ideal inclusions. Quotient
units and coefficient actions are the native original unit-extension constructions.

For original coefficient routes \(u,v:R\to S\) carrying \(I\) into \(J\),
the actual ideal discrepancy is \(d_I(a)=u(a)-v(a)\), using native additive
ideal maps and original ideal coefficients.

Source: derived here.
-/
def idealRingRouteDiscrepancy (I : Ideal R) (J : Ideal S) (u v : R →+* S)
    (hu : I ≤ J.comap u) (hv : I ≤ J.comap v) : I →+ J :=
  idealCoefficientAddMap I J u hu - idealCoefficientAddMap I J v hv

/-- **The actual ideal discrepancy retains the original ambient coefficient difference.**
Fix arbitrary original ring routes \(u,v:R\to S\), actual two-sided
ideals \(I,J\), and the displayed original ideal inclusions. Quotient
units and coefficient actions are the native original unit-extension constructions.

For original \(a\in I\), the target ideal subtype has carrier exactly
\(u(a)-v(a)\), with the original coefficient maps and membership retained.

Source: derived here.
-/
theorem idealRingRouteDiscrepancy_value (I : Ideal R) (J : Ideal S) (u v : R →+* S)
    (hu : I ≤ J.comap u) (hv : I ≤ J.comap v) (a : I) :
    (idealRingRouteDiscrepancy I J u v hu hv a).val = u a.val - v a.val := rfl

/-- **Congruent original routes make their actual ideal discrepancy equivariant.**
Fix arbitrary original ring routes \(u,v:R\to S\), actual two-sided
ideals \(I,J\), and the displayed original ideal inclusions. Quotient
units and coefficient actions are the native original unit-extension constructions.

For zero original products in \(I,J\), congruence of \(u,v\) modulo \(J\)
gives the same native quotient-unit coefficient. The actual difference satisfies
\(d_I(q\cdot a)=\bar u(q)\cdot d_I(a)\), retaining original unit lifts and ideal coefficients.

Source: derived here.
-/
theorem idealRingRouteDiscrepancy_action (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (u v : R →+* S)
    (hu : I ≤ J.comap u) (hv : I ≤ J.comap v) (h : ∀ r : R, u r - v r ∈ J)
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0)
    (q : (R ⧸ I)ˣ) (a : I) :
    idealRingRouteDiscrepancy I J u v hu hv (quotientUnitIdealAction I hI q a) =
      quotientUnitIdealAction J hJ (quotientUnitCoefficientMap I J u hu q)
        (idealRingRouteDiscrepancy I J u v hu hv a) := by
  change idealCoefficientAddMap I J u hu (quotientUnitIdealAction I hI q a) -
      idealCoefficientAddMap I J v hv (quotientUnitIdealAction I hI q a) = _
  rw [quotientUnitIdealAction_coefficient_naturality,
    quotientUnitIdealAction_coefficient_naturality]
  have hq : quotientUnitCoefficientMap I J v hv q = quotientUnitCoefficientMap I J u hu q := by
    rw [quotientUnitCoefficient_congruent_routes I J u v hu hv h]
  rw [hq]
  exact ((quotientUnitIdealAction J hJ
    (quotientUnitCoefficientMap I J u hu q)).map_sub _ _).symm

/-- **The actual ideal discrepancy agrees with the original ambient derivation difference.**
Fix arbitrary original ring routes \(u,v:R\to S\), actual two-sided
ideals \(I,J\), and the displayed original ideal inclusions. Quotient
units and coefficient actions are the native original unit-extension constructions.

For original routes congruent modulo \(J\), the actual \(d_I(a)\)
is the restriction of \(\delta(a)=u(a)-v(a)\) to the original ideal element.
The equality retains both original coefficient routes and ideal memberships.

Source: derived here.
-/
theorem idealRingRouteDiscrepancy_derivation_value (I : Ideal R) (J : Ideal S)
    (u v : R →+* S) (hu : I ≤ J.comap u) (hv : I ≤ J.comap v)
    (h : ∀ r : R, u r - v r ∈ J) (a : I) :
    idealRingRouteDiscrepancy I J u v hu hv a =
      congruentRingCoefficientDifference J u v h a.val := by
  apply Subtype.ext
  rfl

end MathlibExt.UnitExtensionCoefficients
