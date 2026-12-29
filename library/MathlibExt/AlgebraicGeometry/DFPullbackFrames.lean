/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFSectionPullback
public import MathlibExt.AlgebraicGeometry.DFZariskiFrames
public import MathlibExt.AlgebraicGeometry.LineSectionScalars
import MathlibExt.AlgebraicGeometry.SphericalTwists.UnitComparison

/-!
# Pullback of a local frame

Express a local frame as a trivialization on the corresponding open subscheme. Evaluation
at one identifies the section of the pulled trivialization using the native pullback
comparisons for composition.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

open CoherentCurveLinearSeries LineBundleTaskContracts LineSectionScalars

universe u

variable {X Y : Scheme.{u}} {L M : X.Modules} {U : X.Opens} {V : Y.Opens}

/-- Evaluate a morphism from the structure module at the global unit. -/
def value (φ : Section L) : Γ(L, ⊤) := φ.app ⊤ (1 : Γ(X, ⊤))

/-- Evaluating a section morphism followed by `ψ` at the unit gives `ψ` on the global value of
the section. -/
theorem value_comp (φ : Section L) (ψ : L ⟶ M) :
    value (φ ≫ ψ) = ψ.app ⊤ (value φ) := rfl

/-- The restriction of a section morphism's global value to `U` is its value on the unit over
`U`. -/
theorem res_value (φ : Section L) (U : X.Opens) :
    L.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (value φ) = φ.app U (1 : Γ(X, U)) := by
  rw [value, ← app_res]
  exact congrArg (φ.app U) (map_one (X.presheaf.map (homOfLE le_top).op).hom)

/-- A morphism from the structure module is determined by its value on the global unit,
by `UnitComparison.unit_hom_ext`. -/
theorem value_injective : Function.Injective (value (L := L)) :=
  fun _ _ h => UnitComparison.unit_hom_ext h

/-- The morphism from the structure module defined by a global section sends the unit to that
section, by `UnitComparison.fromTop_app` on the top open. -/
theorem value_fromTop (s : Γ(L, ⊤)) : value (fromTop L s) = s := by
  have h := UnitComparison.fromTop_app L s ⊤
  change value (fromTop L s) = L.presheaf.map (𝟙 _) s at h
  rwa [L.presheaf.map_id, ConcreteCategory.id_apply] at h

/-- Evaluating a pulled-back section morphism at the unit gives the pullback of its global
value. -/
theorem value_pullbackSection (f : Y ⟶ X) (φ : Section L) :
    value (pullbackSection f φ) = localPullbackOn f L ⊤ ⊤ le_rfl (value φ) := by
  let e := pullbackStructureModuleIso f
  have he : e.hom.app ⊤ (localPullbackOn f (structureModule X) ⊤ ⊤ le_rfl (1 : Γ(X, ⊤))) =
      (1 : Γ(Y, ⊤)) :=
    (unit_localPullbackOn f (V := ⊤) le_rfl (1 : Γ(X, ⊤))).trans
      (map_one (f.appLE ⊤ ⊤ le_rfl).hom)
  have hi := congrArg (e.inv.app ⊤) he
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    Iso.hom_inv_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hi
  change ((pullback f).map φ).app ⊤ (e.inv.app ⊤ (1 : Γ(Y, ⊤))) = _
  rw [← hi, map_localPullbackOn]
  rfl

/-- The section on an open subscheme obtained by multiplying in the restriction,
then comparing restriction with pullback. -/
def sectionOver (s : Γ(L, U)) : Section ((pullback U.ι).obj L) :=
  smulSectionHom U s ≫ (restrictFunctorIsoPullback U.ι).hom.app L

private theorem value_sectionOver (s : Γ(L, U)) :
    value (sectionOver s) = localPullbackOn U.ι L U ⊤ (fun y _ => y.2) s := by
  unfold sectionOver
  rw [value_comp, value, smulSectionHom_app_apply, map_one, one_smul]
  exact restrict_localPullbackOn U.ι _ _

/-- A section is a frame on `U` if and only if its associated morphism from the structure module
on the open subscheme `U` is an isomorphism. -/
theorem frame_iff_sectionOver (s : Γ(L, U)) : IsFrameOn s U ↔ IsIso (sectionOver s) := by
  rw [isFrameOn_iff_isIso_smulSectionHom, sectionOver]
  exact ⟨fun _ => by infer_instance, fun h => IsIso.of_isIso_fac_right
    (show smulSectionHom U s ≫ (restrictFunctorIsoPullback U.ι).hom.app L = _ from rfl)⟩

private theorem sectionOver_pullback (f : Y ⟶ X) (h : V ≤ f ⁻¹ᵁ U) (s : Γ(L, U)) :
    sectionOver (localPullbackOn f L U V h s) =
      pullbackSection (f.resLE U V h) (sectionOver s) ≫
        (pullbackComp (f.resLE U V h) U.ι).hom.app L ≫
        (pullbackCongr (f.resLE_comp_ι h)).hom.app L ≫ (pullbackComp V.ι f).inv.app L := by
  apply value_injective
  rw [value_sectionOver, value_comp, value_pullbackSection, value_sectionOver,
    Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  let a := f.resLE U V h
  have e := comp_hom_localPullbackOn (V := ⊤) U.ι (fun y _ => y.2) a (W := ⊤) le_rfl s
  have q : ⊤ ≤ (a ≫ U.ι) ⁻¹ᵁ U := fun z _ => (a z).2
  have d := congr_localPullbackOn (a ≫ U.ι) q (f.resLE_comp_ι h) s
  exact (comp_inv_localPullbackOn f h V.ι (fun y _ => y.2) s).symm.trans
    (congrArg (((pullbackComp V.ι f).inv.app L).app ⊤)
      ((congrArg (((pullbackCongr (f.resLE_comp_ι h)).hom.app L).app ⊤) e).trans d).symm)

/-- A local frame on its domain pulls back to a frame on every subopen of the preimage. -/
theorem frame_localPullbackOn (f : Y ⟶ X) (h : V ≤ f ⁻¹ᵁ U)
    {s : Γ(L, U)} (hs : IsFrameOn s U) : IsFrameOn (localPullbackOn f L U V h s) V := by
  have : IsIso (sectionOver s) := (frame_iff_sectionOver s).mp hs
  rw [frame_iff_sectionOver, sectionOver_pullback, pullbackSection]
  infer_instance

end MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections
