/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-!
# Left derived functors from functorial resolutions

The counit of a left derived functor of a functor `F` is an isomorphism at the objects at which `F`
inverts the map from a functorial resolution (`isIso_counit`).
-/

@[expose] public section

open CategoryTheory

namespace MathlibExt.LeftDerivedResolution

variable {C D H : Type*} [Category* C] [Category* D] [Category* H] {W : MorphismProperty C}
  {L : C ⥤ D} [L.IsLocalization W] {F : C ⥤ H} (LF : D ⥤ H) (α : L ⋙ LF ⟶ F)
  (R : C ⥤ C) (ρ : R ⟶ 𝟭 C)

include ρ in
/-- **Counits of left derived functors at resolved objects.** Let `L : C ⥤ D` be a localization
functor for a class `W` of morphisms, `F : C ⥤ H` a functor and `ρ : R ⟶ 𝟭 C` a natural
transformation with components in `W`, such that `R ⋙ F` inverts `W` and `F` inverts `ρ` at every
object `R.obj Y`. If `LF` is a left derived functor of `F` with counit `α`, then `α` is an
isomorphism at every object at which `F` inverts `ρ`. -/
theorem isIso_counit [LF.IsLeftDerivedFunctor α W] (hρ : ∀ X, W (ρ.app X))
    (hR : W.IsInvertedBy (R ⋙ F)) (hR' : ∀ X, IsIso (F.map (ρ.app (R.obj X))))
    (X : C) [IsIso (F.map (ρ.app X))] : IsIso (α.app X) := by
  let G : D ⥤ H := Localization.lift (R ⋙ F) hR L
  let e : L ⋙ G ≅ R ⋙ F := Localization.fac (R ⋙ F) hR L
  let β : L ⋙ G ⟶ F := e.hom ≫ Functor.whiskerRight ρ F ≫ F.leftUnitor.hom
  have hβ : ∀ X, β.app X = e.hom.app X ≫ F.map (ρ.app X) := fun X => by
    change e.hom.app X ≫ F.map (ρ.app X) ≫ 𝟙 _ = _
    rw [Category.comp_id]
  let φ : G ⟶ LF := LF.leftDerivedLift α W G β
  have hφ : ∀ X, φ.app (L.obj X) ≫ α.app X = e.hom.app X ≫ F.map (ρ.app X) := fun X =>
    (LF.leftDerived_fac_app α W G β X).trans (hβ X)
  let σ : R ⋙ L ⋙ LF ⟶ L ⋙ LF := Functor.whiskerRight ρ (L ⋙ LF)
  have hσ : ∀ X, σ.app X = LF.map (L.map (ρ.app X)) := fun X => rfl
  have hLρ : ∀ X, IsIso (L.map (ρ.app X)) := fun X => Localization.inverts L W _ (hρ X)
  have hσ' : IsIso σ := by
    have : ∀ X, IsIso (σ.app X) := fun X => by
      rw [hσ]
      infer_instance
    exact NatIso.isIso_of_isIso_app σ
  let τ : L ⋙ LF ⟶ L ⋙ G := inv σ ≫ Functor.whiskerLeft R α ≫ e.inv
  have hτ : ∀ X, LF.map (L.map (ρ.app X)) ≫ τ.app X = α.app (R.obj X) ≫ e.inv.app X :=
    fun X => by
      rw [← hσ, NatTrans.comp_app, NatTrans.comp_app, ← NatTrans.comp_app_assoc,
        IsIso.hom_inv_id, NatTrans.id_app, Category.id_comp]
      rfl
  let _ : Localization.Lifting L W (L ⋙ LF) LF := ⟨Iso.refl _⟩
  let _ : Localization.Lifting L W (L ⋙ G) G := ⟨Iso.refl _⟩
  let ψ : LF ⟶ G := Localization.liftNatTrans L W (L ⋙ LF) (L ⋙ G) LF G τ
  have hψ : ∀ X, ψ.app (L.obj X) = τ.app X := fun X => by
    refine (Localization.liftNatTrans_app L W (L ⋙ LF) (L ⋙ G) LF G τ X).trans ?_
    change 𝟙 _ ≫ τ.app X ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
  have h1 : ψ ≫ φ = 𝟙 LF := by
    apply LF.leftDerived_ext α W
    ext X
    change (ψ.app (L.obj X) ≫ φ.app (L.obj X)) ≫ α.app X = 𝟙 _ ≫ α.app X
    have := hLρ X
    rw [Category.assoc, hφ, hψ, Category.id_comp, ← cancel_epi (LF.map (L.map (ρ.app X))),
      reassoc_of% (hτ X), Iso.inv_hom_id_app_assoc]
    exact (α.naturality (ρ.app X)).symm
  have h2 : IsIso (φ.app (L.obj X) ≫ ψ.app (L.obj X)) := by
    have := hLρ X
    have h3 : G.map (L.map (ρ.app X)) ≫ φ.app (L.obj X) ≫ ψ.app (L.obj X) =
        e.hom.app (R.obj X) ≫ F.map (ρ.app (R.obj X)) ≫ e.inv.app X := by
      have h4 : G.map (L.map (ρ.app X)) ≫ φ.app (L.obj X) =
          φ.app (L.obj (R.obj X)) ≫ LF.map (L.map (ρ.app X)) := φ.naturality _
      rw [hψ, ← Category.assoc, h4, Category.assoc, hτ, reassoc_of% (hφ (R.obj X))]
    have := hR' X
    have h4 : IsIso (G.map (L.map (ρ.app X)) ≫ φ.app (L.obj X) ≫ ψ.app (L.obj X)) := by
      rw [h3]
      infer_instance
    exact IsIso.of_isIso_comp_left (G.map (L.map (ρ.app X))) _
  have h5 : ψ.app (L.obj X) ≫ φ.app (L.obj X) = 𝟙 _ := by
    rw [← NatTrans.comp_app, h1, NatTrans.id_app]
  have h6 : IsIso (φ.app (L.obj X)) := by
    have h7 : Mono (φ.app (L.obj X)) := by
      have : Mono (φ.app (L.obj X) ≫ ψ.app (L.obj X)) := inferInstance
      exact mono_of_mono _ (ψ.app (L.obj X))
    have h8 : IsSplitEpi (φ.app (L.obj X)) := IsSplitEpi.mk' ⟨_, h5⟩
    exact isIso_of_mono_of_isSplitEpi _
  have h9 : IsIso (φ.app (L.obj X) ≫ α.app X) := by
    rw [hφ]
    infer_instance
  exact IsIso.of_isIso_comp_left (φ.app (L.obj X)) _

end MathlibExt.LeftDerivedResolution
