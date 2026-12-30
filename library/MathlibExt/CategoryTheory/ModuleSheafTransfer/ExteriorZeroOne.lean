/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.TensorPresentation

/-!
# Exterior powers in degrees zero and one

The sectionwise identifications of scalars and vectors with their zeroth and first exterior
powers are natural for semilinear restrictions, and hence pass to sheaves.
-/

open CategoryTheory Opposite CategoryTheory.MonoidalCategory
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
open MathlibExt.CategoryTheory.NativeRingInverseImages
open MathlibExt.CategoryTheory.RingSheafModuleTensors
open scoped TensorProduct
namespace SheafOfModules.InverseImage.LowDegrees
open SheafOfModules.InverseImage
@[expose] public noncomputable section
variable {C : Type 1} [Category.{1} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
  (S : Sheaf J CommRingCat.{1}) (M W : Modules S)

attribute [local instance] SectionMaps.sectionRing SectionMaps.sectionModule

/-- The unit presheaf is isomorphic to the zeroth exterior presheaf of the module. -/
def zeroRaw : PresheafOfModules.unit (moduleRing S).obj ≅
    PresheafOfModules.extPow.{_, _, 1, 0} (O := S.obj) 0 W.val :=
  PresheafOfModules.isoMk (fun U =>
    (exteriorPower.zeroEquiv (S.obj.obj U) (W.val.obj U)).symm.toModuleIso)
    fun {U V} a => ModuleCat.hom_ext (LinearMap.ext fun r => by
      change (exteriorPower.zeroEquiv (S.obj.obj V) (W.val.obj V)).symm ((S.obj.map a).hom r) =
        (PresheafOfModules.extPow.{_, _, 1, 0} (O := S.obj) 0 W.val).map a
          ((exteriorPower.zeroEquiv (S.obj.obj U) (W.val.obj U)).symm r)
      simp only [exteriorPower.zeroEquiv_symm_apply]
      erw [PresheafOfModules.map_smul, PresheafOfModules.extPow_map_ιMulti.{_, _, 1, 0}]
      congr 2
      exact Subsingleton.elim _ _)

/-- A module presheaf is isomorphic to its first exterior presheaf. -/
def oneRaw : W.val ≅ PresheafOfModules.extPow.{_, _, 1, 0} (O := S.obj) 1 W.val :=
  PresheafOfModules.isoMk (fun U =>
    (exteriorPower.oneEquiv (S.obj.obj U) (W.val.obj U)).symm.toModuleIso)
    fun {_U _V} a => ModuleCat.hom_ext (LinearMap.ext fun w =>
      (PresheafOfModules.extPow_map_ιMulti.{_, _, 1, 0} 1 W.val a (fun _ => w)).symm)

/-- Sheafify a presentation of a sheaf’s underlying module presheaf by an isomorphism. -/
def realize {X : Modules S} {P : PresheafOfModules.{1} (moduleRing S).obj}
    (e : X.val ≅ P) : X ≅ (moduleSheafification S).obj P :=
  (asIso ((Tensor.adj S).counit.app X)).symm ≪≫ (moduleSheafification S).mapIso e

/-- The presheaf component of the module sheafification unit. -/
abbrev shUnit (P : PresheafOfModules.{1} (moduleRing S).obj) := (Tensor.adj S).unit.app P

/-- The sheafified presentation on a section is the presheaf isomorphism followed by the unit. -/
lemma realize_unit {X : Modules S} {P : PresheafOfModules.{1} (moduleRing S).obj}
    (e : X.val ≅ P) (U : Cᵒᵖ) (x : X.val.obj U) :
    ((realize S e).hom.val.app U).hom x = ((shUnit S P).app U).hom ((e.hom.app U).hom x) := by
  let A := Tensor.adj S
  let forget := SheafOfModules.forget (moduleRing S) ⋙ PresheafOfModules.restrictScalars (𝟙
      (moduleRing S).obj)
  let ε := asIso (A.counit.app X)
  have triangle : A.unit.app (forget.obj X) = forget.map ε.inv := by
    rw [← cancel_mono (forget.map ε.hom), ← forget.map_comp, ε.inv_hom_id, forget.map_id]
    exact A.right_triangle_components X
  have natural := A.unit.naturality e.hom
  change e.hom ≫ A.unit.app P = A.unit.app X.val ≫ forget.map
      ((moduleSheafification S).map e.hom) at natural
  have h : forget.map (realize S e).hom = e.hom ≫ A.unit.app P := by
    exact (forget.map_comp ε.inv _).trans ((congrArg (· ≫ _) triangle.symm).trans natural.symm)
  exact congrArg (fun k : forget.obj X ⟶ _ => (k.app U).hom x) h

/-- The structure module is isomorphic to the zeroth exterior sheaf. -/
def zeroSheaf : SheafOfModules.unit (moduleRing S) ≅ exterior S W 0 :=
  realize S (zeroRaw S W)

/-- A module sheaf is isomorphic to its first exterior sheaf. -/
def oneSheaf : W ≅ exterior S W 1 := realize S (oneRaw S W)

end
end SheafOfModules.InverseImage.LowDegrees
