/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Morphisms.ClosedImmersionAffineRestriction.SectionMap

/-! Identity, composition and germs of closed-immersion section restrictions. -/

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

/-- The coefficient restriction from an affine open to itself is the identity. -/
theorem closedImmersionAffineRestrictionMap_refl (a : Γ(X, f ⁻¹ᵁ U)) :
    closedImmersionAffineRestrictionMap f U U hU hU le_rfl a = a := by
  rw [closedImmersionAffineRestrictionMap_apply]
  have h := X.presheaf.map_id (Opposite.op (f ⁻¹ᵁ U))
  simpa only [homOfLE_refl, CategoryTheory.op_id, CategoryTheory.ConcreteCategory.id_apply] using!
    congrArg (fun k : Γ(X, f ⁻¹ᵁ U) ⟶ Γ(X, f ⁻¹ᵁ U) => k a) h

/-- The coefficient restrictions compose along a chain of three affine opens. -/
theorem closedImmersionAffineRestrictionMap_trans
    (Z : Y.Opens) (hZ : IsAffineOpen Z) (hZV : Z ≤ V) (a : Γ(X, f ⁻¹ᵁ U)) :
    closedImmersionAffineRestrictionMap f V Z hV hZ hZV
        (closedImmersionAffineRestrictionMap f U V hU hV hVU a) =
      closedImmersionAffineRestrictionMap f U Z hU hZ (hZV.trans hVU) a := by
  rw [closedImmersionAffineRestrictionMap_apply, closedImmersionAffineRestrictionMap_apply,
    closedImmersionAffineRestrictionMap_apply]
  have h := X.presheaf.map_comp
    (homOfLE (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hx => hVU hx)).op
    (homOfLE (show f ⁻¹ᵁ Z ≤ f ⁻¹ᵁ V from fun _ hx => hZV hx)).op
  exact (congrArg (fun k : Γ(X, f ⁻¹ᵁ U) ⟶ Γ(X, f ⁻¹ᵁ Z) => k a) h).symm

/-- The coefficient restriction preserves the germ at every point of the smaller preimage. -/
theorem closedImmersionAffineRestrictionMap_germ
    (x : X) (hx : f x ∈ V) (a : Γ(X, f ⁻¹ᵁ U)) :
    X.presheaf.germ (f ⁻¹ᵁ V) x hx
        (closedImmersionAffineRestrictionMap f U V hU hV hVU a) =
      X.presheaf.germ (f ⁻¹ᵁ U) x (hVU hx) a := by
  rw [closedImmersionAffineRestrictionMap_apply]
  exact X.presheaf.germ_res_apply
    (homOfLE (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hz => hVU hz)) x hx a

end ClosedCoefficient
end AlgebraicGeometry
