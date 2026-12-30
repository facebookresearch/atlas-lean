/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.SectionMaps

/-!
# The forward map on exterior powers

Exterior powers of the semilinear section maps commute with restriction. The sheafification
adjunction extends them to maps on sheaf exterior powers.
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

/-- Restricting the sheafification unit of a wedge gives the wedge of the restricted sections. -/
theorem exteriorUnit_wedge_natural (A : Sheaf K CommRingCat.{1}) (P : Modules A) (n : ℕ)
    {U V : Dᵒᵖ} (a : U ⟶ V) (v : Fin n → P.val.obj U) :
    (exterior A P n).val.map a (exteriorUnit A P n U (exteriorPower.ιMulti _ n v)) =
      exteriorUnit A P n V (exteriorPower.ιMulti _ n fun i => P.val.map a (v i)) := by
  let F := PresheafOfModules.extPow.{_, _, 1, 0} (O := A.obj) n P.val
  let η := (PresheafOfModules.sheafificationAdjunction (R := moduleRing A)
    (𝟙 (moduleRing A).obj)).unit.app F
  exact (PresheafOfModules.naturality_apply η a (exteriorPower.ιMulti _ n v)).symm.trans
    (congrArg (η.app V) (PresheafOfModules.extPow_map_ιMulti.{_, _, 1, 0} n P.val a v))

/-- Apply the exterior power of the semilinear component, then the target exterior unit. -/
def wedgeSection {M : Modules S} {P : Modules R}
    (g : M ⟶ (modulePushforward G S R φ).obj P) (n : ℕ) (U : Cᵒᵖ) :
    (⋀[S.obj.obj U]^n (M.val.obj U)) →ₛₗ[scalarApp φ U] (exterior R P n).val.obj (G.op.obj U) :=
  (exteriorUnit R P n (G.op.obj U)).comp (ExteriorAlgebra.powMapₛₗ n _ (sectionMap g U))

omit [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}] in
/-- On a pure wedge, the exterior section map takes the wedge of the component images. -/
lemma wedgeSection_ι {M : Modules S} {P : Modules R}
    (g : M ⟶ (modulePushforward G S R φ).obj P) (n : ℕ) (U : Cᵒᵖ) (v : Fin n → M.val.obj U) :
    wedgeSection g n U (exteriorPower.ιMulti _ n v) =
      exteriorUnit R P n _ (exteriorPower.ιMulti _ n fun i => sectionMap g U (v i)) :=
  congrArg (exteriorUnit R P n _) (ExteriorAlgebra.powMapₛₗ_ιMulti n _ (sectionMap g U) v)

/-- The map from the exterior presheaf to the underlying presheaf of the pushforward. -/
def wedgeRaw {M : Modules S} {P : Modules R}
    (g : M ⟶ (modulePushforward G S R φ).obj P) (n : ℕ) :
    PresheafOfModules.extPow.{_, _, 1, 0} (O := S.obj) n M.val ⟶
      ((modulePushforward G S R φ).obj (exterior R P n)).val where
  app U := by
    let R₀ := (moduleRing S).obj.obj U
    let X : ModuleCat.{1} R₀ := (PresheafOfModules.extPow.{_, _, 1, 0} (O := S.obj) n M.val).obj U
    let Y : ModuleCat.{1} R₀ := ((modulePushforward G S R φ).obj (exterior R P n)).val.obj U
    exact ModuleCat.ofHom (R := R₀) (X := X) (Y := Y)
      { toFun := wedgeSection g n U
        map_add' := (wedgeSection g n U).map_add
        map_smul' := (wedgeSection g n U).map_smulₛₗ }
  naturality {U V} a := by
    apply ModuleCat.hom_ext
    apply ExteriorAlgebra.powMapₛₗ_ext (R := S.obj.obj U) (S := S.obj.obj U)
    intro v
    change wedgeSection g n V ((PresheafOfModules.extPow.{_, _, 1, 0} (O := S.obj) n M.val).map a
      (exteriorPower.ιMulti _ n v)) =
      (exterior R P n).val.map (G.op.map a) (wedgeSection g n U (exteriorPower.ιMulti _ n v))
    refine (congrArg (wedgeSection g n V)
      (PresheafOfModules.extPow_map_ιMulti.{_, _, 1, 0} n M.val a v)).trans ?_
    refine (wedgeSection_ι g n V _).trans ?_
    refine Eq.trans ?_ ((congrArg ((exterior R P n).val.map (G.op.map a))
      (wedgeSection_ι g n U v)).symm)
    refine Eq.trans ?_ (exteriorUnit_wedge_natural R P n (G.op.map a) _).symm
    exact congrArg (fun t => exteriorUnit R P n _ (exteriorPower.ιMulti _ n t))
      (funext fun i => PresheafOfModules.naturality_apply g.val a (v i))

/-- The adjoint extension of the exterior section map over the source sheafification. -/
def wedgePush {M : Modules S} {P : Modules R}
    (g : M ⟶ (modulePushforward G S R φ).obj P) (n : ℕ) :
    exterior S M n ⟶ (modulePushforward G S R φ).obj (exterior R P n) :=
  ((PresheafOfModules.sheafificationAdjunction (R := moduleRing S) (𝟙 (moduleRing S).obj)).homEquiv
    (PresheafOfModules.extPow.{_, _, 1, 0} (O := S.obj) n M.val)
    ((modulePushforward G S R φ).obj (exterior R P n))).symm (wedgeRaw g n)

/-- The sheaf exterior comparison on a sheafification unit is the original section map. -/
theorem wedgePush_unit {M : Modules S} {P : Modules R}
    (g : M ⟶ (modulePushforward G S R φ).obj P) (n : ℕ) (U : Cᵒᵖ)
    (w : ⋀[S.obj.obj U]^n (M.val.obj U)) :
    sectionMap (wedgePush g n) U (exteriorUnit S M n U w) = wedgeSection g n U w := by
  let A := PresheafOfModules.sheafificationAdjunction (R := moduleRing S) (𝟙 (moduleRing S).obj)
  let M₀ := PresheafOfModules.extPow.{_, _, 1, 0} (O := S.obj) n M.val
  let P₀ := (modulePushforward G S R φ).obj (exterior R P n)
  have h := (A.homEquiv M₀ P₀).apply_symm_apply (wedgeRaw g n)
  have hh := (A.homEquiv_unit (X := M₀) (Y := P₀) (f := (A.homEquiv M₀ P₀).symm
      (wedgeRaw g n))).symm.trans h
  exact congrArg (fun k : M₀ ⟶ (SheafOfModules.forget _ ⋙
    PresheafOfModules.restrictScalars (𝟙 (moduleRing S).obj)).obj P₀ => (k.app U).hom w) hh

end
end SheafOfModules.InverseImage.SectionMaps
