/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Whiskering

/-!
# Homology normalization of a lift through a single-object functor

An existing lift `L⋙S≅G` and the native single-homology unit `S⋙H≅id`
construct the comparison `G≅K⋙S` from `G⋙H≅K`. Its homology component
recovers the original comparison. No choice of the lift changes that
characteristic, so the statement applies to the canonical truncation lift.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory.Functor

universe uE vE uC vC uD vD

variable {E : Type uE} [Category.{vE} E]
  {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (S : C ⥤ D) (H : D ⥤ C) (η : S ⋙ H ≅ 𝟭 C)
  (L K : E ⥤ C) (G : E ⥤ D) (e₁ : L ⋙ S ≅ G) (γ : G ⋙ H ≅ K)

/-- The lift comparison has the original homology normalization on each object. -/
lemma singleLiftHomologyNormalization (X : E) :
    let e₂ : L ≅ K := L.rightUnitor.symm ≪≫
      Functor.isoWhiskerLeft L η.symm ≪≫ (Functor.associator L S H).symm ≪≫
        Functor.isoWhiskerRight e₁ H ≪≫ γ
    let e : G ≅ K ⋙ S := e₁.symm ≪≫ Functor.isoWhiskerRight e₂ S
    H.map (e.hom.app X) ≫ η.hom.app (K.obj X) = γ.hom.app X := by
  dsimp only
  let e₂ : L ≅ K := L.rightUnitor.symm ≪≫
    Functor.isoWhiskerLeft L η.symm ≪≫ (Functor.associator L S H).symm ≪≫
      Functor.isoWhiskerRight e₁ H ≪≫ γ
  let e : G ≅ K ⋙ S := e₁.symm ≪≫ Functor.isoWhiskerRight e₂ S
  change H.map (e.hom.app X) ≫ η.hom.app (K.obj X) = γ.hom.app X
  have hη : H.map (S.map (e₂.hom.app X)) ≫ η.hom.app (K.obj X) =
      η.hom.app (L.obj X) ≫ e₂.hom.app X := η.hom.naturality (e₂.hom.app X)
  let o := η.app (L.obj X)
  calc
    _ = H.map (e₁.inv.app X) ≫ H.map (S.map (e₂.hom.app X)) ≫
        η.hom.app (K.obj X) := by
      simp only [e, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
        isoWhiskerRight_hom, whiskerRight_app, Functor.map_comp, Category.assoc]
    _ = H.map (e₁.inv.app X) ≫ η.hom.app (L.obj X) ≫ e₂.hom.app X := by rw [hη]
    _ = H.map (e₁.inv.app X) ≫ o.hom ≫ o.inv ≫
        H.map (e₁.hom.app X) ≫ γ.hom.app X := by
      simp only [e₂, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
        isoWhiskerLeft_hom, whiskerLeft_app, isoWhiskerRight_hom, whiskerRight_app,
        Functor.rightUnitor_inv_app, Functor.associator_inv_app,
        Category.id_comp, o, Iso.app_hom, Iso.app_inv]
    _ = H.map (e₁.inv.app X) ≫ H.map (e₁.hom.app X) ≫ γ.hom.app X := by
      rw [o.hom_inv_id_assoc]
    _ = (H.map (e₁.inv.app X) ≫ H.map (e₁.hom.app X)) ≫ γ.hom.app X :=
      (Category.assoc _ _ _).symm
    _ = H.map (e₁.inv.app X ≫ e₁.hom.app X) ≫ γ.hom.app X := by rw [← H.map_comp]
    _ = γ.hom.app X := by
      rw [Iso.inv_hom_id_app e₁ X, H.map_id, Category.id_comp]

end CategoryTheory.Functor
