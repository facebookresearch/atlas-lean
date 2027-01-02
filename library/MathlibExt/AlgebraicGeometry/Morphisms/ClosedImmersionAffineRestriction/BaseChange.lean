/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Category.ModuleCat.SurjectiveScalarBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Restriction of section coefficients along a closed immersion

For a closed immersion `f : X ⟶ Y` and affine opens `V ≤ U` of `Y`, extending the scalars of the
sections of `X` over the preimage of `U` along the restriction from `U` to `V` gives the
sections over the preimage of `V`. The proof uses that the kernel of `f` over `U` generates its
kernel over `V`. On a pure tensor, the comparison is the image of the scalar times the
restricted section.
-/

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

include hU hV in
/-- For affine opens `V ≤ U` of the target, the kernel of `f` on sections over `U` generates its
kernel on sections over `V`. -/
theorem closedImmersionAffineRestriction_kernel :
    (RingHom.ker (f.app U).hom).map (Y.presheaf.map (homOfLE hVU).op).hom =
      RingHom.ker (f.app V).hom := by
  simpa only [Scheme.Hom.ker_apply] using!
    f.ker.map_ideal (U := ⟨V, hV⟩) (V := ⟨U, hU⟩) hVU

/-- For affine opens `V ≤ U`, extending the scalars of the sections over the preimage of `U` to
the sections of `Y` over `V` gives the sections over the preimage of `V`. -/
@[expose] def closedImmersionAffineRestrictionIso :
    (ModuleCat.extendScalars (Y.presheaf.map (homOfLE hVU).op).hom).obj
        ((ModuleCat.restrictScalars (f.app U).hom).obj
          (ModuleCat.of Γ(X, f ⁻¹ᵁ U) Γ(X, f ⁻¹ᵁ U))) ≅
      (ModuleCat.restrictScalars (f.app V).hom).obj
        (ModuleCat.of Γ(X, f ⁻¹ᵁ V) Γ(X, f ⁻¹ᵁ V)) := by
  exact ModuleCat.surjectiveScalarBaseChangeIso
    Γ(Y, U) Γ(Y, V) Γ(X, f ⁻¹ᵁ U) Γ(X, f ⁻¹ᵁ V)
    (f.app U).hom (f.app V).hom (Y.presheaf.map (homOfLE hVU).op).hom
    (f.app_surjective U hU) (f.app_surjective V hV)
    (closedImmersionAffineRestriction_kernel f U V hU hV hVU)

/-- On a pure tensor, the comparison is the image of the scalar times the restricted section. -/
theorem closedImmersionAffineRestrictionIso_hom_tmul (s : Γ(Y, V)) (a : Γ(X, f ⁻¹ᵁ U)) :
    (closedImmersionAffineRestrictionIso f U V hU hV hVU).hom
        (s ⊗ₜ[Γ(Y, U), (Y.presheaf.map (homOfLE hVU).op).hom] a) =
      (f.app V s) * X.presheaf.map
        (homOfLE (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hz => hVU hz)).op a := by
  let δ := (X.presheaf.map
    (homOfLE (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hz => hVU hz)).op).hom
  have hδ : δ.comp (f.app U).hom =
      (f.app V).hom.comp (Y.presheaf.map (homOfLE hVU).op).hom :=
    (congrArg CommRingCat.Hom.hom (f.naturality (homOfLE hVU).op)).symm
  unfold closedImmersionAffineRestrictionIso
  exact ModuleCat.surjectiveScalarBaseChangeIso_hom_tmul
    Γ(Y, U) Γ(Y, V) Γ(X, f ⁻¹ᵁ U) Γ(X, f ⁻¹ᵁ V)
    (f.app U).hom (f.app V).hom (Y.presheaf.map (homOfLE hVU).op).hom
    (f.app_surjective U hU) (f.app_surjective V hV)
    (closedImmersionAffineRestriction_kernel f U V hU hV hVU) δ hδ s a

end ClosedCoefficient
end AlgebraicGeometry
