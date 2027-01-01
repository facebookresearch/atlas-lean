/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Comparing localized functors on a common replacement
-/

open CategoryTheory.Functor

namespace CategoryTheory.Localization

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- Let `Q` localize `W` and let `σ : S ⟶ 𝟭 C` have components in `W`. Two functors `A` and
`B` out of the localization are naturally isomorphic if their composites with `Q` map to a common
functor by transformations that are invertible on the objects `S.obj X`. The isomorphism
intertwines these transformations at every object of `C`. -/
public theorem exists_iso_of_replacement {Q : C ⥤ D} (W : MorphismProperty C) [Q.IsLocalization W]
    {S : C ⥤ C} (σ : S ⟶ 𝟭 C) (hσ : ∀ X, W (σ.app X))
    {A B : D ⥤ E} {T : C ⥤ E} (α : Q ⋙ A ⟶ T) (β : Q ⋙ B ⟶ T)
    (ha : ∀ X, IsIso (α.app (S.obj X))) (hb : ∀ X, IsIso (β.app (S.obj X))) :
    ∃ e : A ≅ B, ∀ X, e.hom.app (Q.obj X) ≫ β.app X = α.app X := by
  have hi (F : D ⥤ E) : IsIso (whiskerRight σ (Q ⋙ F)) := by
    have (X : C) : IsIso ((whiskerRight σ (Q ⋙ F)).app X) := by
      have := inverts Q W _ (hσ X)
      exact F.map_isIso (Q.map (σ.app X))
    exact NatIso.isIso_of_isIso_app _
  have : ∀ X, IsIso ((whiskerLeft S α).app X) := ha
  have : ∀ X, IsIso ((whiskerLeft S β).app X) := hb
  have := NatIso.isIso_of_isIso_app (whiskerLeft S α)
  have := NatIso.isIso_of_isIso_app (whiskerLeft S β)
  let e : Q ⋙ A ≅ Q ⋙ B := (asIso (whiskerRight σ (Q ⋙ A))).symm ≪≫
    asIso (whiskerLeft S α) ≪≫ (asIso (whiskerLeft S β)).symm ≪≫ asIso (whiskerRight σ (Q ⋙ B))
  let I := whiskeringLeftFunctor' Q W E
  refine ⟨I.preimageIso e, fun X => ?_⟩
  have h : (I.preimageIso (X := A) (Y := B) e).hom.app (Q.obj X) = e.hom.app X :=
    congr_app (I.map_preimage (X := A) (Y := B) e.hom) X
  rw [h]
  suffices e.hom ≫ β = α from congr_app this X
  dsimp only [e, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  rw [Category.assoc, Category.assoc, Category.assoc, IsIso.inv_comp_eq]
  have nat : whiskerRight σ (Q ⋙ B) ≫ β = whiskerLeft S β ≫ whiskerRight σ T :=
    NatTrans.ext (funext fun Y => β.naturality (σ.app Y))
  rw [nat, IsIso.inv_hom_id_assoc]
  exact NatTrans.ext (funext fun Y => (α.naturality (σ.app Y)).symm)

end CategoryTheory.Localization
