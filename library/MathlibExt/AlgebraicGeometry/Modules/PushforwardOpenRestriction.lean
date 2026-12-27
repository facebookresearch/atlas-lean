/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
/-
Historical source credit for the direct-image restriction comparison:
copyright (c) 2026 @junekim623, released under Apache 2.0.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.OpenImmersionBaseChange.Adjunction

/-!
# Open restriction of the direct image of a module

Restricting a direct image to an open of the target is naturally isomorphic to the direct image
of the restriction. On sections, the two maps are transport along the equality of two opens.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)

/-- The direct image of modules commutes naturally with restriction to a target open. -/
def pushforwardOpenRestrictionIso :
    pushforward f ⋙ restrictFunctor U.ι ≅
      restrictFunctor (f ⁻¹ᵁ U).ι ⋙ pushforward (f ∣_ U) :=
  NatIso.ofComponents
    (fun M => openImmersionBaseChangeIso f (f ∣_ U) (f ⁻¹ᵁ U).ι U.ι
      (isPullback_morphismRestrict f U) M)
    (fun φ => openImmersionBaseChange_naturality f (f ∣_ U) (f ⁻¹ᵁ U).ι U.ι
      (isPullback_morphismRestrict f U) φ)

/-- On sections, the forward map is transport along the equality of the two opens. -/
theorem pushforwardOpenRestrictionIso_hom_app_apply (M : X.Modules)
    (D : U.toScheme.Opens)
    (s : ((pushforward f ⋙ restrictFunctor U.ι).obj M).val.obj (op D)) :
    ((pushforwardOpenRestrictionIso f U).hom.app M).app D s =
      M.presheaf.map (eqToHom (image_morphismRestrict_preimage f U D)).op s := by
  rfl

/-- On sections, the inverse map is transport along the opposite equality. -/
theorem pushforwardOpenRestrictionIso_inv_app_apply (M : X.Modules)
    (D : U.toScheme.Opens)
    (s : ((restrictFunctor (f ⁻¹ᵁ U).ι ⋙ pushforward (f ∣_ U)).obj M).val.obj (op D)) :
    ((pushforwardOpenRestrictionIso f U).inv.app M).app D s =
      M.presheaf.map (eqToHom (image_morphismRestrict_preimage f U D).symm).op s := by
  rfl

end AlgebraicGeometry.Scheme.Modules
