/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Morphisms.ClosedImmersionAffineRestriction.BaseChange

/-! Restriction of the closed-immersion section coefficient and its evaluation. -/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings

namespace AlgebraicGeometry

universe u

section ClosedCoefficient

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
variable (U V : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U)

/-- Restriction of sections from the preimage of `U` to the preimage of `V`, as a map of modules
over the sections of `Y` over `U`. -/
def closedImmersionAffineRestrictionMap :
    (ModuleCat.restrictScalars (f.app U).hom).obj
        (ModuleCat.of Γ(X, f ⁻¹ᵁ U) Γ(X, f ⁻¹ᵁ U)) ⟶
      (ModuleCat.restrictScalars (Y.presheaf.map (homOfLE hVU).op).hom).obj
        ((ModuleCat.restrictScalars (f.app V).hom).obj
          (ModuleCat.of Γ(X, f ⁻¹ᵁ V) Γ(X, f ⁻¹ᵁ V))) :=
  ModuleCat.surjectiveScalarRestrictionMap
    Γ(Y, U) Γ(Y, V) Γ(X, f ⁻¹ᵁ U) Γ(X, f ⁻¹ᵁ V)
    (f.app U).hom (f.app V).hom (Y.presheaf.map (homOfLE hVU).op).hom
    (f.app_surjective U hU) (f.app_surjective V hV)
    (closedImmersionAffineRestriction_kernel f U V hU hV hVU)

/-- The coefficient restriction is the restriction map of the structure sheaf. -/
theorem closedImmersionAffineRestrictionMap_apply (a : Γ(X, f ⁻¹ᵁ U)) :
    closedImmersionAffineRestrictionMap f U V hU hV hVU a =
      X.presheaf.map (homOfLE
        (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hx => hVU hx)).op a := by
  let δ := (X.presheaf.map (homOfLE
    (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hx => hVU hx)).op).hom
  have hδ : δ.comp (f.app U).hom =
      (f.app V).hom.comp (Y.presheaf.map (homOfLE hVU).op).hom :=
    (congrArg CommRingCat.Hom.hom (f.naturality (homOfLE hVU).op)).symm
  unfold closedImmersionAffineRestrictionMap
  exact ModuleCat.surjectiveScalarRestrictionMap_apply
    Γ(Y, U) Γ(Y, V) Γ(X, f ⁻¹ᵁ U) Γ(X, f ⁻¹ᵁ V)
    (f.app U).hom (f.app V).hom (Y.presheaf.map (homOfLE hVU).op).hom
    (f.app_surjective U hU) (f.app_surjective V hV)
    (closedImmersionAffineRestriction_kernel f U V hU hV hVU) δ hδ a

end ClosedCoefficient
end AlgebraicGeometry
