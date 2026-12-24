/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeIndDifferentialContexts

/-!
# The section maps of the ordinary sheaf tensor

For a field `k`, assume sheafification of `k`-module presheaves and an `OrdinaryMonoidalSource`
on `X`. Ordinary sections then have a natural tensor map and a unit map. Over `ℂ`, given
`CompactSheafSource ℂ X` and `IndSpaceSource X`, these maps make the forgetful functor from
sheaves to presheaves lax braided.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryInverseMonoidal

open _root_.CategoryTheory _root_.CategoryTheory.Functor _root_.CategoryTheory.MonoidalCategory
open TopologicalSpace Opposite CompactSupportIndSheaves IndSheafMonoidalModels
open NativeIndDifferentialContexts

section

variable (k : Type) [Field k] (X : TopCat.{0})
  [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)] [S : OrdinaryMonoidalSource k X]

/-- The map taking two ordinary sections to their tensor in the supplied sheaf tensor. -/
def sectionTensor (F G : OrdinarySheaf k X) : F.obj ⊗ G.obj ⟶ (F ⊗ G).obj :=
  toSheafify (Opens.grothendieckTopology X) (F.obj ⊗ G.obj) ≫
    (S.tensorComparison.inv.app (F, G)).hom

/-- The map taking a constant presheaf section to the supplied tensor unit. -/
def sectionUnit : 𝟙_ ((Opens X)ᵒᵖ ⥤ ModuleCat.{0} k) ⟶ (𝟙_ (OrdinarySheaf k X)).obj :=
  toSheafify (Opens.grothendieckTopology X) _ ≫ S.unitComparison.inv.hom

/-- The section tensorator is natural in both sheaves. -/
theorem sectionTensor_natural {F G H K : OrdinarySheaf k X} (a : F ⟶ H) (b : G ⟶ K) :
    (a.hom ⊗ₘ b.hom) ≫ sectionTensor k X H K = sectionTensor k X F G ≫ (a ⊗ₘ b).hom := by
  let j := Opens.grothendieckTopology X
  have h := congrArg (fun m ↦ m.hom) (S.tensorComparison.inv.naturality
    (show (F, G) ⟶ (H, K) from (a, b)))
  let m := a.hom ⊗ₘ b.hom
  let c : sheafify j (H.obj ⊗ K.obj) ⟶ (H ⊗ K).obj := (S.tensorComparison.inv.app (H, K)).hom
  let d : sheafify j (F.obj ⊗ G.obj) ⟶ (F ⊗ G).obj := (S.tensorComparison.inv.app (F, G)).hom
  change m ≫ toSheafify j _ ≫ c = (toSheafify j _ ≫ d) ≫ (a ⊗ₘ b).hom
  rw [← Category.assoc, toSheafify_naturality, Category.assoc, Category.assoc]
  exact congrArg (fun t ↦ toSheafify j (F.obj ⊗ G.obj) ≫ t) h

end

variable (X : TopCat.{0}) [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)]
  [CompactSheafSource ℂ X] [C : IndSpaceSource X]

/-- Forgetting the sheaf condition preserves tensor sections laxly and respects the braiding. -/
@[instance_reducible]
def forgetLaxBraided : (sheafToPresheaf (Opens.grothendieckTopology X)
    (ModuleCat.{0} ℂ)).LaxBraided := by
  let R := sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)
  letI lax : R.LaxMonoidal := LaxMonoidal.ofTensorHom (sectionUnit ℂ X) (sectionTensor ℂ X)
    (fun a b ↦ sectionTensor_natural ℂ X a b) (fun F G H ↦ by
      apply NatTrans.ext
      funext U
      apply ModuleCat.hom_ext
      apply TensorProduct.ext_threefold
      exact C.associatorValues F G H U.unop) (fun F ↦ by
      apply NatTrans.ext
      funext U
      apply (cancel_epi (λ_ (F.obj.obj U)).inv).1
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      change (1 : ℂ) • s = _
      rw [one_smul]
      exact (C.leftUnitValues F U.unop s).symm) (fun F ↦ by
      apply NatTrans.ext
      funext U
      apply (cancel_epi (ρ_ (F.obj.obj U)).inv).1
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      change (1 : ℂ) • s = _
      rw [one_smul]
      exact (C.rightUnitValues F U.unop s).symm)
  refine { lax with braided := fun F G ↦ ?_ }
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  exact C.braidingValues F G U.unop

end MathlibExt.AlgebraicGeometry.OrdinaryInverseMonoidal
