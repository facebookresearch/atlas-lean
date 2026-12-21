/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmoothSpecialFibreDVR

/-!
# Tests for local rings of smooth schemes at generic points of the special fibre
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.SmoothSpecialFibreDVR

open IsLocalRing CategoryTheory _root_.AlgebraicGeometry

universe u

/-- At a generic point of the special fibre of a smooth scheme over a DVR, the local ring is a DVR
and the image of a uniformizer of the base generates its maximal ideal. -/
example (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R] (X : Scheme.{u})
    (f : X ⟶ Spec R) [Smooth f] (η : X) (hη : f η = closedPoint R)
    (hgen : ∀ y, y ⤳ η → f y = closedPoint R → y = η) (ϖ : R) (hϖ : Irreducible ϖ) :
    haveI := isDomain_stalk_of_smooth f η
    IsDiscreteValuationRing (X.presheaf.stalk η) ∧
      maximalIdeal (X.presheaf.stalk η) =
        Ideal.span {((Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ η trivial) ϖ} :=
  ⟨isDiscreteValuationRing_stalk_of_smooth_of_generic_specialFiber f hη hgen,
    maximalIdeal_stalk_eq_span_of_smooth_of_generic_specialFiber f hη hgen hϖ⟩

end MathlibExtTest.AlgebraicGeometry.SmoothSpecialFibreDVR
