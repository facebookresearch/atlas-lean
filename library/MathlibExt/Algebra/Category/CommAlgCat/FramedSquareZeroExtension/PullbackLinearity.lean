/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Scalar
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PullbackPushout
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PullbackBaer
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Scalar compatibility of base pullback

For a base map f : S′ → S, the coefficient module is restricted along f.
Restriction sends multiplication by f(r) to multiplication by r. The comparison
between coefficient pushout and base pullback therefore identifies the two
scalar actions on framed extension classes.

The scalar ring k has an independent universe. The algebras S and S′ and the
coefficient module have carrier universe u; their extension-class quotients
have universe max v (u + 1).
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat

open FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S S' : CommAlgCat.{u} k}
  {M : ModuleCat.{u} ↥S}

private theorem restrictScalarCoefficient (f : S' ⟶ S) (r : ↥S') :
    ((ModuleCat.restrictScalars f.hom.toRingHom).map
      (ModuleCat.ofHom (X := M) (Y := M)
        ((f.hom r) • (LinearMap.id : M.carrier →ₗ[↥S] M.carrier)))).hom =
      r • (LinearMap.id :
        ((ModuleCat.restrictScalars f.hom.toRingHom).obj M).carrier →ₗ[↥S']
          ((ModuleCat.restrictScalars f.hom.toRingHom).obj M).carrier) := by
  ext m
  rfl

/-- Base pullback carries the action of f(r) to the restricted action of r. -/
theorem exalcommPullback_smul (f : S' ⟶ S) (r : ↥S') (c : Exalcomm S M) :
    exalcommPullback f (f.hom r • c) = r • exalcommPullback f c := by
  simpa only [exalcomm_smul_eq_pushout, restrictScalarCoefficient] using
    exalcommPullback_pushout f
      ((f.hom r) • (LinearMap.id : M.carrier →ₗ[↥S] M.carrier)) c

/-- Base pullback is S′-linear after restricting the source extension-class module along f. -/
def exalcommPullbackLinearMap (f : S' ⟶ S) :
    ((ModuleCat.restrictScalars f.hom.toRingHom).obj
      (ModuleCat.of ↥S (Exalcomm S M))).carrier →ₗ[↥S']
      Exalcomm S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj M) where
  toFun := exalcommPullbackHom f
  map_add' := (exalcommPullbackHom f).map_add
  map_smul' r c := by
    change exalcommPullback f (f.hom r • c) = r • exalcommPullback f c
    exact exalcommPullback_smul f r c

/-- The linear map retains the underlying pullback function on extension classes. -/
@[simp]
theorem exalcommPullbackLinearMap_apply (f : S' ⟶ S) (c : Exalcomm S M) :
    exalcommPullbackLinearMap f c = exalcommPullback f c := rfl

end CommAlgCat
