/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.ExteriorZeroOne

/-!
# Coefficient terms in degrees zero and one

After tensoring the two low-degree exterior identifications with a coefficient module, their
component formulas still use the original sheafification units.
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
/-- The monoidal structure on module presheaves supplied by the commutative ring presheaf. -/
local instance presheafMonoidal : MonoidalCategory (PresheafOfModules.{1} (moduleRing S).obj) :=
  inferInstanceAs (MonoidalCategory (PresheafOfModulesOfCommRing.{1} S.obj))

/-- Identify the coefficient module with its tensor product with the zeroth exterior sheaf. -/
def coeffZero : M ≅ tensor S M (exterior S W 0) :=
  realize S ((ρ_ (show PresheafOfModulesOfCommRing.{1} S.obj from M.val)).symm ≪≫
    (Iso.refl M.val ⊗ᵢ (SheafOfModules.forget _).mapIso (zeroSheaf S W)))

/-- Tensor the degree-one exterior isomorphism with the coefficient module. -/
def coeffOne : tensor S M W ≅ tensor S M (exterior S W 1) :=
  (moduleSheafification S).mapIso (Iso.refl (show PresheafOfModulesOfCommRing.{1} S.obj from M.val)
      ⊗ᵢ
    (SheafOfModules.forget _).mapIso (oneSheaf S W))

/-- The degree-zero identification tensors a coefficient section with the unit empty wedge. -/
theorem coeffZero_unit (U : Cᵒᵖ) (m : M.val.obj U) :
    ((coeffZero S M W).hom.val.app U).hom m = generator S M (exterior S W 0) U m
      (exteriorUnit S W 0 U (exteriorPower.ιMulti _ 0 (fun i => i.elim0))) := by
  let r := (ρ_ (show PresheafOfModulesOfCommRing.{1} S.obj from M.val)).symm ≪≫
    (Iso.refl M.val ⊗ᵢ (SheafOfModules.forget _).mapIso (zeroSheaf S W))
  refine (realize_unit S r U m).trans ?_
  have h := realize_unit S (X := SheafOfModules.unit (moduleRing S)) (zeroRaw S W) U
      (1 : S.obj.obj U)
  change ((zeroSheaf S W).hom.val.app U).hom (1 : S.obj.obj U) = exteriorUnit S W 0 U
    ((exteriorPower.zeroEquiv (S.obj.obj U) (W.val.obj U)).symm 1) at h
  have h₀ : (exteriorPower.zeroEquiv (S.obj.obj U) (W.val.obj U)).symm 1 =
      exteriorPower.ιMulti (S.obj.obj U) 0 (fun i => i.elim0) := by
    apply (exteriorPower.zeroEquiv _ _).injective
    rw [LinearEquiv.apply_symm_apply, exteriorPower.zeroEquiv_ιMulti]
  exact congrArg (generator S M _ U m) (h.trans (congrArg (exteriorUnit S W 0 U) h₀))

/-- The degree-one identification takes a pure tensor to the corresponding one-vector wedge
tensor. -/
theorem coeffOne_unit (U : Cᵒᵖ) (m : M.val.obj U) (w : W.val.obj U) :
    ((coeffOne S M W).hom.val.app U).hom (generator S M W U m w) =
      generator S M (exterior S W 1) U m (exteriorUnit S W 1 U
        ((exteriorPower.oneEquiv (S.obj.obj U) (W.val.obj U)).symm w)) := by
  let r := (Iso.refl (show PresheafOfModulesOfCommRing.{1} S.obj from M.val) ⊗ᵢ
    (SheafOfModules.forget _).mapIso (oneSheaf S W))
  have nat := (Tensor.adj S).unit.naturality r.hom
  have h := congrArg (fun k : _ ⟶ _ => (PresheafOfModules.Hom.app k U).hom
      (m ⊗ₜ[S.obj.obj U] w)) nat
  exact h.symm.trans (congrArg (generator S M _ U m) (realize_unit S (oneRaw S W) U w))

end
end SheafOfModules.InverseImage.LowDegrees
