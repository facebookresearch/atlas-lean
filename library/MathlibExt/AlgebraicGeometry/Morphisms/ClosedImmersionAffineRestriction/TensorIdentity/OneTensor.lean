/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Morphisms.ClosedImmersionAffineRestriction.SectionMapLaws

/-! Evaluation of the closed-immersion coefficient comparison on the unit tensor. -/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings

namespace AlgebraicGeometry

universe u

namespace ClosedImmersionAffineRestrictionIdentity

/-- The section-ring restriction of an affine open to itself. -/
abbrev sectionRestriction (Y : Scheme.{u}) (U : Y.Opens) : Γ(Y, U) →+* Γ(Y, U) :=
  (Y.presheaf.map (homOfLE (le_rfl : U ≤ U)).op).hom

/-- The sections of `X` over the preimage of `U`, as a module over the sections of `Y` over `U`.
-/
abbrev coefficient {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    ModuleCat.{u} Γ(Y, U) :=
  (ModuleCat.restrictScalars (f.app U).hom).obj (ModuleCat.of Γ(X, f ⁻¹ᵁ U) Γ(X, f ⁻¹ᵁ U))

/-- The coefficient comparison from an affine open to itself, as a morphism to `coefficient f U`.
-/
abbrev comparisonHom {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
    (U : Y.Opens) (hU : IsAffineOpen U) :
    (ModuleCat.extendScalars (sectionRestriction Y U)).obj (coefficient f U) ⟶ coefficient f U :=
  (closedImmersionAffineRestrictionIso f U U hU hU le_rfl).hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
variable (U : Y.Opens) (hU : IsAffineOpen U)

/-- Under the extension–restriction adjunction, the comparison from an affine open to itself
corresponds to the identity on elements. -/
theorem homEquiv_apply (a : coefficient f U) :
    ((ModuleCat.extendRestrictScalarsAdj (sectionRestriction Y U)).homEquiv
      (coefficient f U) (coefficient f U) (comparisonHom f U hU)) a = a := by
  rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply (comparisonHom f U hU) a]
  change Γ(X, f ⁻¹ᵁ U) at a
  have ht := closedImmersionAffineRestrictionIso_hom_tmul f U U hU hU le_rfl (1 : Γ(Y, U)) a
  have hsection : X.presheaf.map (homOfLE
      (show f ⁻¹ᵁ U ≤ f ⁻¹ᵁ U from fun _ hx => hx)).op a = a :=
    (closedImmersionAffineRestrictionMap_apply f U U hU hU le_rfl a).symm.trans
      (closedImmersionAffineRestrictionMap_refl f U hU a)
  have hscalar : (f.app U (1 : Γ(Y, U))) * a = a :=
    (congrArg (fun x : Γ(X, f ⁻¹ᵁ U) => x * a) (f.app U).hom.map_one).trans (one_mul a)
  exact ht.trans
    ((congrArg (fun x : Γ(X, f ⁻¹ᵁ U) => (f.app U (1 : Γ(Y, U))) * x) hsection).trans hscalar)

end ClosedImmersionAffineRestrictionIdentity
end AlgebraicGeometry
