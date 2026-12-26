/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassModelLocalParameter
public import Mathlib.AlgebraicGeometry.FunctionField

/-! Tests for `MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassModelLocalParameter`. -/

open AlgebraicGeometry CategoryTheory

namespace WeierstrassModelLocalParameterTest

#check @WeierstrassCurve.WeierstrassModel.identityPoint
#check @WeierstrassCurve.WeierstrassModel.restrictIdentity
#check @WeierstrassCurve.WeierstrassModel.exists_unit_restrictIdentity_eq_of_span_eq
#check @WeierstrassCurve.WeierstrassModel.restrictIdentity_cube_eq_sq_iff_of_span_eq

variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {E : WeierstrassCurve K} [E.IsElliptic] (M : E.WeierstrassModel R)

/-- With the same local parameter and numerators twice, the iff specializes to a tautology. -/
example {t a b : M.𝒲.presheaf.stalk M.identityPoint}
    (ht : Ideal.span {t} = RingHom.ker M.restrictIdentity)
    {x y : FractionRing (M.𝒲.presheaf.stalk M.identityPoint)}
    (hx : algebraMap _ _ t ^ 2 * x = algebraMap _ _ a)
    (hy : algebraMap _ _ t ^ 3 * y = algebraMap _ _ b) :
    M.restrictIdentity a ^ 3 = M.restrictIdentity b ^ 2 ↔
      M.restrictIdentity a ^ 3 = M.restrictIdentity b ^ 2 :=
  M.restrictIdentity_cube_eq_sq_iff_of_span_eq ht ht hx hy hx hy

/-- The restriction along the identity section sends `1` to `1`. -/
example : M.restrictIdentity 1 = 1 := map_one _

/-- `restrictIdentity` is Mathlib's restriction to the closed point along `ε`. -/
example : M.restrictIdentity = (Scheme.stalkClosedPointTo M.ε).hom := rfl

/-- Mathlib's local-hom instance for `stalkClosedPointTo` gives `restrictIdentity` local. -/
example : IsLocalHom M.restrictIdentity := Scheme.isLocalHom_stalkClosedPointTo' M.ε

/-- A change of local parameter from `t` to `t' = -t`, with separately supplied cleared
numerators: the unit `c` with `t' = c t` is `-1`, so the coefficient at pole order two is
unchanged and the coefficient at pole order three changes sign. -/
example {t a b a' b' : M.𝒲.presheaf.stalk M.identityPoint} (ht0 : t ≠ 0)
    (ht : Ideal.span {t} = RingHom.ker M.restrictIdentity)
    {x y : FractionRing (M.𝒲.presheaf.stalk M.identityPoint)}
    (hx : algebraMap _ _ t ^ 2 * x = algebraMap _ _ a)
    (hy : algebraMap _ _ t ^ 3 * y = algebraMap _ _ b)
    (hx' : algebraMap _ _ (-t) ^ 2 * x = algebraMap _ _ a')
    (hy' : algebraMap _ _ (-t) ^ 3 * y = algebraMap _ _ b') :
    M.restrictIdentity a' = M.restrictIdentity a ∧
      M.restrictIdentity b' = -M.restrictIdentity b := by
  have : IsDomain (M.𝒲.presheaf.stalk M.identityPoint) := (M.normal _).1
  have ht' : Ideal.span {-t} = RingHom.ker M.restrictIdentity := by
    rw [Ideal.span_singleton_neg, ht]
  obtain ⟨c, hc, -, ha, hb⟩ := M.exists_unit_restrictIdentity_eq_of_span_eq ht ht' hx hy hx' hy'
  have hc1 : (c : M.𝒲.presheaf.stalk M.identityPoint) = -1 := by
    have h : ((c : M.𝒲.presheaf.stalk M.identityPoint) + 1) * t = 0 := by
      rw [add_mul, ← hc]
      ring
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_right ht0)
  rw [ha, hb, hc1, map_neg, map_one]
  constructor <;> ring

/-- The theorems apply to rational functions on an integral total space, as elements of Mathlib's
function field `M.𝒲.functionField`, a fraction field of the local ring. -/
example [IsIntegral M.𝒲] {t t' a b a' b' : M.𝒲.presheaf.stalk M.identityPoint}
    (ht : Ideal.span {t} = RingHom.ker M.restrictIdentity)
    (ht' : Ideal.span {t'} = RingHom.ker M.restrictIdentity) {x y : M.𝒲.functionField}
    (hx : algebraMap _ _ t ^ 2 * x = algebraMap _ _ a)
    (hy : algebraMap _ _ t ^ 3 * y = algebraMap _ _ b)
    (hx' : algebraMap _ _ t' ^ 2 * x = algebraMap _ _ a')
    (hy' : algebraMap _ _ t' ^ 3 * y = algebraMap _ _ b') :
    M.restrictIdentity a' ^ 3 = M.restrictIdentity b' ^ 2 ↔
      M.restrictIdentity a ^ 3 = M.restrictIdentity b ^ 2 :=
  M.restrictIdentity_cube_eq_sq_iff_of_span_eq ht ht' hx hy hx' hy'

end WeierstrassModelLocalParameterTest
