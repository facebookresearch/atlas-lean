/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Morphisms.ClosedImmersionAffineRestriction.TensorIdentity.OneTensor
import MathlibExt.AlgebraicGeometry.Morphisms.ClosedImmersionAffineRestriction.TensorIdentity.ScalarExtension

/-! Typed scalar-extension endpoints for the closed-immersion identity comparison. -/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings

namespace AlgebraicGeometry

universe u

namespace ClosedImmersionAffineRestrictionIdentity

/-- Presheaf identity supplies the scalar transport for restriction to the same open. -/
theorem sectionRestriction_eq_id (Y : Scheme.{u}) (U : Y.Opens) :
    sectionRestriction Y U = RingHom.id Γ(Y, U) := by
  simpa only [sectionRestriction, homOfLE_refl, CategoryTheory.op_id] using!
    congrArg CommRingCat.Hom.hom (Y.presheaf.map_id (Opposite.op U))

/-- The comparison from an affine open to itself is `extendScalarsId`, through
`sectionRestriction_eq_id`. -/
theorem comparisonHom_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
    (U : Y.Opens) (hU : IsAffineOpen U) :
    comparisonHom f U hU =
      eqToHom (congrArg
        (fun k : Γ(Y, U) →+* Γ(Y, U) => (ModuleCat.extendScalars k).obj (coefficient f U))
        (sectionRestriction_eq_id Y U)) ≫
      (ModuleCat.extendScalarsId Γ(Y, U)).hom.app (coefficient f U) := by
  exact ModuleCat.hom_eq_identityExtension_of_homEquiv_apply
    (coefficient f U) (sectionRestriction Y U) (sectionRestriction_eq_id Y U)
    (comparisonHom f U hU) (homEquiv_apply f U hU)

end ClosedImmersionAffineRestrictionIdentity
end AlgebraicGeometry
