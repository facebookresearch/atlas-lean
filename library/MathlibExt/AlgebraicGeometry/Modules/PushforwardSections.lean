/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Modules.Affine

/-!
# Sections of the direct image of a module

The sections of a direct image over an open are the sections of the module over its preimage,
with scalars restricted along the section map of the morphism. The comparison is the identity on
sections.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The sections of a direct image over `U` are the sections over the preimage of `U`, with
scalars restricted. -/
def pushforwardSectionsIso {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (M : X.Modules) :
    ((Scheme.Modules.pushforward f).obj M).val.obj (op U) ≅
      (ModuleCat.restrictScalars (f.app U).hom).obj (M.val.obj (op (f ⁻¹ᵁ U))) := by
  let A : ModuleCat.{u} Γ(Y, U) := ((Scheme.Modules.pushforward f).obj M).val.obj (op U)
  let B : ModuleCat.{u} Γ(Y, U) :=
    (ModuleCat.restrictScalars (f.app U).hom).obj (M.val.obj (op (f ⁻¹ᵁ U)))
  let e : (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).obj A ≅
      (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).obj B := Iso.refl _
  refine ModuleCat.isoMk e ?_
  intro r
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro s
  rfl

/-- The comparison is the identity on sections. -/
theorem pushforwardSectionsIso_hom_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (M : X.Modules)
    (s : ((Scheme.Modules.pushforward f).obj M).val.obj (op U)) :
    (pushforwardSectionsIso f U M).hom.hom s = s := rfl

/-- The inverse comparison is the identity on sections. -/
theorem pushforwardSectionsIso_inv_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (M : X.Modules)
    (s : (ModuleCat.restrictScalars (f.app U).hom).obj (M.val.obj (op (f ⁻¹ᵁ U)))) :
    (pushforwardSectionsIso f U M).inv.hom s = s := rfl

/-- Evaluating a direct image at `U` is naturally isomorphic to evaluating at the preimage of `U`
and restricting scalars. -/
def pushforwardEvaluationIso {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    Scheme.Modules.pushforward f ⋙ SheafOfModules.evaluation Y.ringCatSheaf (op U) ≅
      SheafOfModules.evaluation X.ringCatSheaf (op (f ⁻¹ᵁ U)) ⋙
        ModuleCat.restrictScalars (f.app U).hom :=
  NatIso.ofComponents (fun M => pushforwardSectionsIso f U M) (by
    intro M N α
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    rfl)

end AlgebraicGeometry.Scheme.Modules
