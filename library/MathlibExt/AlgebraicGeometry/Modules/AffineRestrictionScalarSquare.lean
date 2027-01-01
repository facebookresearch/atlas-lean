/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Category.ModuleCat.LocalizationScalarSquare
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Restriction of scalars and affine principal opens

Let `f : X ⟶ Y` be a morphism and `U` an affine open of `Y` with affine preimage. For a
principal open of `U`, the section maps of `f` and the two restriction maps form a commuting
square, and both restrictions are localizations. For every module over the sections on the
preimage, localization therefore commutes with restriction of scalars along the section maps of
`f`.
-/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings

namespace AlgebraicGeometry

universe u

section AffineSquare

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable (U : Y.Opens) (hU : IsAffineOpen U) (hX : IsAffineOpen (f ⁻¹ᵁ U))
variable (r : Γ(Y, U))

include hX in
/-- Restriction to the preimage of a principal open is localization at the image of its element.
-/
private theorem affineBasicOpenSourceRestriction_isLocalization :
    letI : Algebra Γ(X, f ⁻¹ᵁ U) Γ(X, f ⁻¹ᵁ Y.basicOpen r) :=
      (X.presheaf.map (homOfLE
        (show f ⁻¹ᵁ Y.basicOpen r ≤ f ⁻¹ᵁ U from fun _ hx => Y.basicOpen_le r hx)).op).hom.toAlgebra
    IsLocalization ((Submonoid.powers r).map (f.app U).hom) Γ(X, f ⁻¹ᵁ Y.basicOpen r) := by
  have hloc := hX.isLocalization_of_eq_basicOpen (f.app U r)
    (homOfLE (show f ⁻¹ᵁ Y.basicOpen r ≤ f ⁻¹ᵁ U from fun _ hx => Y.basicOpen_le r hx))
    (Scheme.preimage_basicOpen f r)
  simpa only [Submonoid.map_powers] using! hloc

include hU in
/-- Restriction to a principal open is localization at its element. -/
private theorem affineBasicOpenTargetRestriction_isLocalization :
    letI : Algebra Γ(Y, U) Γ(Y, Y.basicOpen r) :=
      (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op).hom.toAlgebra
    IsLocalization (Submonoid.powers r) Γ(Y, Y.basicOpen r) :=
  hU.isLocalization_of_eq_basicOpen r (homOfLE (Y.basicOpen_le r)) rfl

/-- The section maps of `f` commute with restriction to a principal open and to its preimage. -/
private theorem affineBasicOpenRestriction_triangle :
    (f.app (Y.basicOpen r)).hom.comp
      (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op).hom =
        (X.presheaf.map (homOfLE
          (show f ⁻¹ᵁ Y.basicOpen r ≤ f ⁻¹ᵁ U from fun _ hx => Y.basicOpen_le r hx)).op).hom.comp
          (f.app U).hom :=
  congrArg CommRingCat.Hom.hom (f.naturality (homOfLE (Y.basicOpen_le r)).op)

/-- Restricting scalars along `f` and then extending them to a principal open agrees with
extending them to the preimage of the principal open and then restricting them along `f`. -/
def affineSupportedBasicOpenIso (M : ModuleCat.{u} Γ(X, f ⁻¹ᵁ U)) :
    (ModuleCat.extendScalars (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op).hom).obj
        ((ModuleCat.restrictScalars (f.app U).hom).obj M) ≅
      (ModuleCat.restrictScalars (f.app (Y.basicOpen r)).hom).obj
        ((ModuleCat.extendScalars (X.presheaf.map (homOfLE
          (show f ⁻¹ᵁ Y.basicOpen r ≤ f ⁻¹ᵁ U from fun _ hx => Y.basicOpen_le r hx)).op).hom).obj M) :=
  ModuleCat.localizationScalarSquareIso
    Γ(Y, U) Γ(X, f ⁻¹ᵁ U) Γ(Y, Y.basicOpen r) Γ(X, f ⁻¹ᵁ Y.basicOpen r)
    (f.app U).hom (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op).hom
    (X.presheaf.map (homOfLE
      (show f ⁻¹ᵁ Y.basicOpen r ≤ f ⁻¹ᵁ U from fun _ hx => Y.basicOpen_le r hx)).op).hom
    (f.app (Y.basicOpen r)).hom (Submonoid.powers r)
    (affineBasicOpenRestriction_triangle f U r)
    (affineBasicOpenTargetRestriction_isLocalization U hU r)
    (affineBasicOpenSourceRestriction_isLocalization f U hX r) M

/-- On a pure tensor, the comparison applies the section map of `f` to the scalar and keeps the
module element. -/
theorem affineSupportedBasicOpenIso_hom_tmul
    (M : ModuleCat.{u} Γ(X, f ⁻¹ᵁ U)) (s : Γ(Y, Y.basicOpen r)) (m : M) :
    (affineSupportedBasicOpenIso f U hU hX r M).hom
      (s ⊗ₜ[Γ(Y, U), (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op).hom] m) =
        f.app (Y.basicOpen r) s ⊗ₜ[Γ(X, f ⁻¹ᵁ U),
          (X.presheaf.map (homOfLE
            (show f ⁻¹ᵁ Y.basicOpen r ≤ f ⁻¹ᵁ U from fun _ hx => Y.basicOpen_le r hx)).op).hom] m := by
  unfold affineSupportedBasicOpenIso
  exact ModuleCat.localizationScalarSquareIso_hom_tmul
    Γ(Y, U) Γ(X, f ⁻¹ᵁ U) Γ(Y, Y.basicOpen r) Γ(X, f ⁻¹ᵁ Y.basicOpen r)
    (f.app U).hom (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op).hom
    (X.presheaf.map (homOfLE
      (show f ⁻¹ᵁ Y.basicOpen r ≤ f ⁻¹ᵁ U from fun _ hx => Y.basicOpen_le r hx)).op).hom
    (f.app (Y.basicOpen r)).hom (Submonoid.powers r)
    (affineBasicOpenRestriction_triangle f U r)
    (affineBasicOpenTargetRestriction_isLocalization U hU r)
    (affineBasicOpenSourceRestriction_isLocalization f U hX r) M s m

/-- The principal-open comparison as an isomorphism of functors of the module. -/
def affineSupportedBasicOpenNatIso :
    ModuleCat.restrictScalars (f.app U).hom ⋙
      ModuleCat.extendScalars (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op).hom ≅
    ModuleCat.extendScalars (X.presheaf.map (homOfLE
      (show f ⁻¹ᵁ Y.basicOpen r ≤ f ⁻¹ᵁ U from fun _ hx => Y.basicOpen_le r hx)).op).hom ⋙
      ModuleCat.restrictScalars (f.app (Y.basicOpen r)).hom :=
  ModuleCat.localizationScalarSquareNatIso
    Γ(Y, U) Γ(X, f ⁻¹ᵁ U) Γ(Y, Y.basicOpen r) Γ(X, f ⁻¹ᵁ Y.basicOpen r)
    (f.app U).hom (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op).hom
    (X.presheaf.map (homOfLE
      (show f ⁻¹ᵁ Y.basicOpen r ≤ f ⁻¹ᵁ U from fun _ hx => Y.basicOpen_le r hx)).op).hom
    (f.app (Y.basicOpen r)).hom (Submonoid.powers r)
    (affineBasicOpenRestriction_triangle f U r)
    (affineBasicOpenTargetRestriction_isLocalization U hU r)
    (affineBasicOpenSourceRestriction_isLocalization f U hX r)

end AffineSquare
end AlgebraicGeometry
