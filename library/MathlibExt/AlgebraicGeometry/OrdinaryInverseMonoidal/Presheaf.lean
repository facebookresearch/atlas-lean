/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.OrdinaryInverseMonoidal.Braiding
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Monoidal.Limits.Colimits

/-!
# Inverse image of presheaves and tensor products

For a commutative ring `k` and a continuous map `f : Y ⟶ X`, inverse image from presheaves
of `k`-modules on `X` to presheaves of `k`-modules on `Y` is braided monoidal for the
pointwise tensor products.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryInverseMonoidal

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TopologicalSpace Opposite

variable (k : Type) [CommRing k] {X Y : TopCat.{0}} (f : Y ⟶ X)

/-- Precomposition respects the pointwise braiding, with identity tensor comparisons. -/
local instance precompositionBraided :
    ((Functor.whiskeringLeft _ _ (ModuleCat.{0} k)).obj (Opens.map f).op).LaxBraided where
  toLaxMonoidal := (Functor.Monoidal.whiskeringLeft _ _).toLaxMonoidal
  braided F G := by
    apply NatTrans.ext
    funext U
    let b := (β_ (F.obj ((Opens.map f).op.obj U)) (G.obj ((Opens.map f).op.obj U))).hom
    exact (Category.id_comp b).trans (Category.comp_id b).symm

/-- Pullback of module presheaves is braided monoidal for their pointwise tensors. -/
@[instance_reducible]
def presheafPullbackBraided : ((Opens.map f).op.lan (H := ModuleCat.{0} k)).Braided := by
  let A := ModuleCat.{0} k
  let K := (Opens.map f).op
  apply braidedLeftAdjoint ((Opens.map f).op.lanAdjunction (ModuleCat.{0} k))
  · apply (K.isIso_lanAdjunction_homEquiv_symm_iff _).2
    apply LeftExtension.IsPointwiseLeftKanExtension.isLeftKanExtension
      (E := LeftExtension.mk _ _)
    intro U
    letI connected : IsConnected (CostructuredArrow K U) := IsFiltered.isConnected _
    exact (isColimitConstCocone _ (𝟙_ A)).ofIsoColimit (Cocone.ext (Iso.refl _))
  · intro F G
    apply (K.isIso_lanAdjunction_homEquiv_symm_iff _).2
    apply LeftExtension.IsPointwiseLeftKanExtension.isLeftKanExtension
      (E := LeftExtension.mk _ _)
    intro U
    letI sifted : IsSifted (CostructuredArrow K U) := IsFiltered.isSifted
    let hF := K.isPointwiseLeftKanExtensionLeftKanExtensionUnit F U
    let hG := K.isPointwiseLeftKanExtensionLeftKanExtensionUnit G U
    apply (IsColimit.tensor hF hG).ofIsoColimit
    refine Cocone.ext (Iso.refl _) (fun j ↦ ?_)
    let uF := (K.leftKanExtensionUnit F).app j.left
    let uG := (K.leftKanExtensionUnit G).app j.left
    let mF := (K.leftKanExtension F).map j.hom
    let mG := (K.leftKanExtension G).map j.hom
    change ((uF ≫ mF) ⊗ₘ (uG ≫ mG)) ≫ 𝟙 _ =
      (((K.lanAdjunction A).unit.app F).app j.left ⊗ₘ
        ((K.lanAdjunction A).unit.app G).app j.left) ≫ 𝟙 _ ≫ (mF ⊗ₘ mG)
    rw [K.lanAdjunction_unit]
    simp only [Category.comp_id, Category.id_comp]
    exact (tensorHom_comp_tensorHom uF uG mF mG).symm

end MathlibExt.AlgebraicGeometry.OrdinaryInverseMonoidal
