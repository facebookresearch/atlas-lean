/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Morphisms.ClosedImmersionAffineRestriction.SectionMapLaws
import MathlibExt.AlgebraicGeometry.Morphisms.ClosedImmersionAffineRestriction.TensorIdentity.Specialization

/-! The closed-immersion affine coefficient comparison along an identity. -/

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

/-- For `V = U`, the coefficient comparison is `extendScalarsId`, through the equality of the
restriction map with the identity ring map. -/
theorem closedImmersionAffineRestrictionIso_hom_refl :
    let R := Γ(Y, U)
    let M := (ModuleCat.restrictScalars (f.app U).hom).obj
      (ModuleCat.of Γ(X, f ⁻¹ᵁ U) Γ(X, f ⁻¹ᵁ U))
    let γ := (Y.presheaf.map (homOfLE (le_rfl : U ≤ U)).op).hom
    let hγ : γ = RingHom.id R := by
      simpa only [homOfLE_refl, CategoryTheory.op_id] using!
        congrArg CommRingCat.Hom.hom (Y.presheaf.map_id (Opposite.op U))
    (closedImmersionAffineRestrictionIso f U U hU hU le_rfl).hom =
      eqToHom (congrArg (fun k => (ModuleCat.extendScalars k).obj M) hγ) ≫
        (ModuleCat.extendScalarsId R).hom.app M := by
  exact ClosedImmersionAffineRestrictionIdentity.comparisonHom_eq f U hU

end ClosedCoefficient
end AlgebraicGeometry
