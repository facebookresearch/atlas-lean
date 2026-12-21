/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassModel
public import MathlibExt.Algebra.Ring.IsUnitWeightedPowers

/-!
# Coefficients at pole orders two and three under a change of local parameter

Let `R` be a discrete valuation ring with fraction field `K`, `E` an elliptic curve over `K` and
`M` an abstract integral Weierstrass model of `E` over `R`, with total space `𝒲` and identity
section `ε : Spec R ⟶ 𝒲`. Let `A` be the local ring of `𝒲` at the reduction `ε(s)` of the
identity (the image of the closed point `s` of `Spec R`), a domain since `𝒲` is normal, and let
`ε^* : A → R` be the restriction of functions along `ε`
(`WeierstrassCurve.WeierstrassModel.restrictIdentity`), whose kernel is the ideal of `ε` in `A`.

If `t` and `t'` both generate the ideal of `ε` and two rational functions `x, y` (elements of the
fraction field of `A`) satisfy `t² x = a`, `t³ y = b`, `t'² x = a'`, `t'³ y = b'` with
`a, b, a', b' ∈ A`, so that `x = a / t² = a' / t'²` and `y = b / t³ = b' / t'³` with
coefficients at pole orders two and three `v = ε^* a`, `v' = ε^* b` and `ε^* a'`, `ε^* b'` along
`ε`, then `t' = c t` for a unit `c` of `A`, `u = ε^* c` is a unit of `R`, and `ε^* a' = u² v`,
`ε^* b' = u³ v'` (`WeierstrassCurve.WeierstrassModel.exists_unit_restrictIdentity_eq_of_span_eq`).
Hence the condition `v³ = v'²` does not depend on the choice of the local parameter
(`WeierstrassCurve.WeierstrassModel.restrictIdentity_cube_eq_sq_iff_of_span_eq`).

## References

* B. Conrad, "Minimal models for elliptic curves", notes (version of 21 November 2015),
  <http://math.stanford.edu/~conrad/papers/minimalmodel.pdf>: proof of Corollary 2.9, p. 5.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace WeierstrassCurve.WeierstrassModel

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type u} [Field K]
  [Algebra R K] [IsFractionRing R K] {E : WeierstrassCurve K} [E.IsElliptic]
  (M : E.WeierstrassModel R)

/-- The reduction `ε(s)` of the identity section: the image under `ε` of the closed point of
`Spec R`. -/
noncomputable def identityPoint : M.𝒲 :=
  M.ε.base (IsLocalRing.closedPoint R)

/-- The restriction of functions along the identity section: the ring map from the local ring of
`𝒲` at `ε(s)` to `R`, the stalk map of `ε` at the closed point followed by Mathlib's
identification of the stalk of `Spec R` at its closed point with `R`. Its kernel is the ideal of
`ε` in the local ring. This is Mathlib's `AlgebraicGeometry.Scheme.stalkClosedPointTo`
for `ε`. -/
noncomputable abbrev restrictIdentity : M.𝒲.presheaf.stalk M.identityPoint →+* R :=
  (Scheme.stalkClosedPointTo M.ε).hom

/-- **Coefficients at pole orders two and three under a change of local parameter.** Let `M` be
an abstract integral Weierstrass model over a discrete valuation ring `R`, `A` the local ring of
its total space at the reduction `ε(s)` of the identity section and `ε^* : A → R` the restriction
along the identity section (`restrictIdentity`). Let `t, t' ∈ A` both generate the ideal `ker ε^*`
of the identity section, and let `x, y` be elements of the fraction field of `A` with `t² x = a`,
`t³ y = b`, `t'² x = a'` and `t'³ y = b'` for some `a, b, a', b' ∈ A`. Then there is a unit `c` of
`A` with `t' = c t`; its value `u = ε^* c` is a unit of `R`; and the coefficients at pole orders two
and three satisfy `ε^* a' = u² ε^* a` and `ε^* b' = u³ ε^* b`.

The source takes `A` to be a local ring of the smooth locus along `ε` and these coefficients to be
units; neither is needed here. That `A` is a domain comes from the normality of the model.

Source: B. Conrad, "Minimal models for elliptic curves", notes (version of 21 November 2015),
<http://math.stanford.edu/~conrad/papers/minimalmodel.pdf>, proof of Corollary 2.9, p. 5: "The
pair `(v, v')` is well-defined up to the transformation `(v, v') ↦ (u² v, u³ v')` for
`u ∈ R^×`, due to possible changes in the choice of `t`". -/
theorem exists_unit_restrictIdentity_eq_of_span_eq
    {t t' a b a' b' : M.𝒲.presheaf.stalk M.identityPoint}
    (ht : Ideal.span {t} = RingHom.ker M.restrictIdentity)
    (ht' : Ideal.span {t'} = RingHom.ker M.restrictIdentity)
    {L : Type*} [CommRing L] [Algebra (M.𝒲.presheaf.stalk M.identityPoint) L]
    [IsFractionRing (M.𝒲.presheaf.stalk M.identityPoint) L] {x y : L}
    (hx : algebraMap _ _ t ^ 2 * x = algebraMap _ _ a)
    (hy : algebraMap _ _ t ^ 3 * y = algebraMap _ _ b)
    (hx' : algebraMap _ _ t' ^ 2 * x = algebraMap _ _ a')
    (hy' : algebraMap _ _ t' ^ 3 * y = algebraMap _ _ b') :
    ∃ c : (M.𝒲.presheaf.stalk M.identityPoint)ˣ, t' = c * t ∧ IsUnit (M.restrictIdentity c) ∧
      M.restrictIdentity a' = M.restrictIdentity c ^ 2 * M.restrictIdentity a ∧
      M.restrictIdentity b' = M.restrictIdentity c ^ 3 * M.restrictIdentity b := by
  have : IsDomain (M.𝒲.presheaf.stalk M.identityPoint) := (M.normal _).1
  obtain ⟨c, hc⟩ := Ideal.span_singleton_eq_span_singleton.mp (ht.trans ht'.symm)
  have htc : t' = ↑c * t := by rw [← hc, mul_comm]
  have hinj := IsFractionRing.injective (M.𝒲.presheaf.stalk M.identityPoint) L
  have ha : a' = ↑c ^ 2 * a := by
    apply hinj
    rw [← hx', map_mul, map_pow, ← hx, htc, map_mul]
    ring
  have hb : b' = ↑c ^ 3 * b := by
    apply hinj
    rw [← hy', map_mul, map_pow, ← hy, htc, map_mul]
    ring
  refine ⟨c, htc, c.isUnit.map _, ?_, ?_⟩
  · rw [ha, map_mul, map_pow]
  · rw [hb, map_mul, map_pow]

/-- **The condition `v³ = v'²` does not depend on the local parameter.** In the situation of
`exists_unit_restrictIdentity_eq_of_span_eq`, `(ε^* a')³ = (ε^* b')²` if and only if
`(ε^* a)³ = (ε^* b)²`.

Source: B. Conrad, "Minimal models for elliptic curves", notes (version of 21 November 2015),
<http://math.stanford.edu/~conrad/papers/minimalmodel.pdf>, proof of Corollary 2.9, p. 5. -/
theorem restrictIdentity_cube_eq_sq_iff_of_span_eq
    {t t' a b a' b' : M.𝒲.presheaf.stalk M.identityPoint}
    (ht : Ideal.span {t} = RingHom.ker M.restrictIdentity)
    (ht' : Ideal.span {t'} = RingHom.ker M.restrictIdentity)
    {L : Type*} [CommRing L] [Algebra (M.𝒲.presheaf.stalk M.identityPoint) L]
    [IsFractionRing (M.𝒲.presheaf.stalk M.identityPoint) L] {x y : L}
    (hx : algebraMap _ _ t ^ 2 * x = algebraMap _ _ a)
    (hy : algebraMap _ _ t ^ 3 * y = algebraMap _ _ b)
    (hx' : algebraMap _ _ t' ^ 2 * x = algebraMap _ _ a')
    (hy' : algebraMap _ _ t' ^ 3 * y = algebraMap _ _ b') :
    M.restrictIdentity a' ^ 3 = M.restrictIdentity b' ^ 2 ↔
      M.restrictIdentity a ^ 3 = M.restrictIdentity b ^ 2 := by
  obtain ⟨c, -, hu, ha, hb⟩ := M.exists_unit_restrictIdentity_eq_of_span_eq ht ht' hx hy hx' hy'
  rw [ha, hb]
  exact hu.pow_two_mul_cube_eq_pow_three_mul_sq_iff _ _

end WeierstrassCurve.WeierstrassModel
