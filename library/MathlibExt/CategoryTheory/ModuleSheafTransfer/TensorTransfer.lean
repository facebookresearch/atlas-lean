/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.SectionMaps

/-!
# The forward map on tensor products

Two maps into pushforwards give a map from the sheaf tensor product into the pushforward of the
target tensor product. Its value on pure tensors determines the comparison.
-/

open CategoryTheory Opposite
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
open MathlibExt.CategoryTheory.NativeRingInverseImages
open MathlibExt.CategoryTheory.RingSheafModuleTensors
open scoped TensorProduct

namespace SheafOfModules.InverseImage.SectionMaps
open SheafOfModules.InverseImage
@[expose] public noncomputable section
variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{1}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
  {D : Type 1} [Category.{1} D] {K : GrothendieckTopology D}
  [HasSheafify K AddCommGrpCat.{1}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
  {G : C ⥤ D} [G.IsContinuous J K] {S : Sheaf J CommRingCat.{1}} {R : Sheaf K CommRingCat.{1}}
  {φ : S ⟶ (G.sheafPushforwardContinuous CommRingCat J K).obj R}

attribute [local instance] sectionRing sectionModule

open PresheafOfModulesOfCommRing.Monoidal

/-- The linear sheafification unit on the tensor product of two section modules. -/
def tensorUnitMap (P Q : Modules R) (U : Dᵒᵖ) :
    P.val.obj U ⊗[R.obj.obj U] Q.val.obj U →ₗ[R.obj.obj U] (tensor R P Q).val.obj U :=
  (((PresheafOfModules.sheafificationAdjunction (R := moduleRing R) (𝟙 (moduleRing R).obj)).unit.app
    (tensorObj (R := R.obj) P.val Q.val)).app U).hom

/-- The natural map on the tensor presheaf induced by two semilinear components. -/
def tensorRaw {M N : Modules S} {P Q : Modules R}
    (g : M ⟶ (modulePushforward G S R φ).obj P) (h : N ⟶ (modulePushforward G S R φ).obj Q) :
    tensorObj (R := S.obj) M.val N.val ⟶ ((modulePushforward G S R φ).obj (tensor R P Q)).val where
  app U := by
    let X := (tensorObj (R := S.obj) M.val N.val).obj U
    let Y := ((modulePushforward G S R φ).obj (tensor R P Q)).val.obj U
    let L := (tensorUnitMap P Q (G.op.obj U)).comp
      (TensorProduct.map (sectionMap g U) (sectionMap h U))
    exact ModuleCat.ofHom (X := X) (Y := Y)
      { toFun := L, map_add' := L.map_add, map_smul' := L.map_smulₛₗ }
  naturality {U V} a := by
    apply ModuleCat.MonoidalCategory.tensor_ext (R := S.obj.obj U) (M₁ := M.val.obj U) (M₂
        := N.val.obj U)
    intro m n
    change generator R P Q _ (sectionMap g V (M.val.map a m)) (sectionMap h V (N.val.map a n)) =
      (tensor R P Q).val.map (G.op.map a) (generator R P Q _ (sectionMap g U m) (sectionMap h U n))
    let η := (PresheafOfModules.sheafificationAdjunction (R := moduleRing R) (𝟙
        (moduleRing R).obj)).unit.app
      (tensorObj (R := R.obj) P.val Q.val)
    refine Eq.trans ?_ (PresheafOfModules.naturality_apply η (G.op.map a)
      (sectionMap g U m ⊗ₜ[R.obj.obj _] sectionMap h U n))
    exact congrArg₂ (generator R P Q _) (PresheafOfModules.naturality_apply g.val a m)
      (PresheafOfModules.naturality_apply h.val a n)

/-- The map on sheaf tensors obtained by extending the map on the tensor presheaf. -/
def tensorPush {M N : Modules S} {P Q : Modules R}
    (g : M ⟶ (modulePushforward G S R φ).obj P) (h : N ⟶ (modulePushforward G S R φ).obj Q) :
    tensor S M N ⟶ (modulePushforward G S R φ).obj (tensor R P Q) :=
  ((PresheafOfModules.sheafificationAdjunction (R := moduleRing S) (𝟙 (moduleRing S).obj)).homEquiv
    (tensorObj (R := S.obj) M.val N.val) ((modulePushforward G S R φ).obj (tensor R P Q))).symm
    (tensorRaw (G := G) (φ := φ) (M := M) (N := N) (P := P) (Q := Q) g h)

/-- The tensor comparison takes a pure tensor generator to the generator of its component images.
-/
theorem tensorPush_unit {M N : Modules S} {P Q : Modules R}
    (g : M ⟶ (modulePushforward G S R φ).obj P) (h : N ⟶ (modulePushforward G S R φ).obj Q)
    (U : Cᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
    sectionMap (tensorPush g h) U (generator S M N U m n) =
      generator R P Q _ (sectionMap g U m) (sectionMap h U n) := by
  let A := PresheafOfModules.sheafificationAdjunction (R := moduleRing S) (𝟙 (moduleRing S).obj)
  let M₀ := tensorObj (R := S.obj) M.val N.val
  let P₀ := (modulePushforward G S R φ).obj (tensor R P Q)
  let b := tensorRaw (G := G) (φ := φ) (M := M) (N := N) (P := P) (Q := Q) g h
  have h₁ := (A.homEquiv_unit (X := M₀) (Y := P₀) (f := (A.homEquiv M₀ P₀).symm b)).symm.trans
    ((A.homEquiv M₀ P₀).apply_symm_apply b)
  exact congrArg (fun k : M₀ ⟶ (SheafOfModules.forget _ ⋙
    PresheafOfModules.restrictScalars (𝟙 (moduleRing S).obj)).obj P₀ => (k.app U).hom
      (m ⊗ₜ[S.obj.obj U] n)) h₁

end
end SheafOfModules.InverseImage.SectionMaps
