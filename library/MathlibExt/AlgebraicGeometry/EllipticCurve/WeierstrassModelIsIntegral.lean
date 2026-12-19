/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassModel
public import MathlibExt.AlgebraicGeometry.FlatGenericFibreDense
import MathlibExt.AlgebraicGeometry.EllipticCurve.ProjectiveSchemeIntegral

/-!
# The total space of a Weierstrass model is integral

Let `M` be an abstract integral Weierstrass model of an elliptic curve `E` over a discrete
valuation ring `R` with fraction field `K`. Its total space `M.𝒲` is an integral scheme
(`WeierstrassCurve.WeierstrassModel.isIntegral`, also an instance): its local rings are domains,
so it is reduced, and its generic fibre, isomorphic to the irreducible scheme `E.ProjectiveScheme`,
is dense since `M.𝒲` is flat over `R`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace WeierstrassCurve.WeierstrassModel

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type u} [Field K]
  [Algebra R K] [IsFractionRing R K] {E : WeierstrassCurve K} [E.IsElliptic]

/-- **The total space of a Weierstrass model is integral.** Let `M` be an abstract integral
Weierstrass model of an elliptic curve `E` over a discrete valuation ring `R`. Then the scheme
`M.𝒲` is integral. -/
theorem isIntegral (M : E.WeierstrassModel R) : IsIntegral M.𝒲 := by
  have (x : M.𝒲) : _root_.IsReduced (M.𝒲.presheaf.stalk x) :=
    haveI := (M.normal x).1
    inferInstance
  have : IsReduced M.𝒲 := isReduced_of_isReduced_stalk _
  have : Flat M.f := M.flat
  have : IrreducibleSpace
      (pullback M.f (Spec.map (CommRingCat.ofHom (algebraMap R K))) : Scheme.{u}) :=
    M.i.inv.surjective.irreducibleSpace M.i.inv.continuous
  have hirr := (IrreducibleSpace.isIrreducible_univ
    (pullback M.f (Spec.map (CommRingCat.ofHom (algebraMap R K))) : Scheme.{u})).image _
    (pullback.fst M.f (Spec.map (CommRingCat.ofHom (algebraMap R K)))).continuous.continuousOn
  rw [Set.image_univ, Scheme.Pullback.range_fst, range_specMap_algebraMap_fractionRing] at hirr
  have : IrreducibleSpace M.𝒲 := by
    rw [irreducibleSpace_def, Set.top_eq_univ,
      ← (dense_preimage_genericPoint_of_flat M.f).closure_eq]
    exact hirr.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

-- The total space of a Weierstrass model is an integral scheme.
attribute [instance] isIntegral

end WeierstrassCurve.WeierstrassModel
