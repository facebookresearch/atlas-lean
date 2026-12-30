/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.GrothendieckTransport.FibreTest
public import MathlibExt.CategoryTheory.GrothendieckTransport.LocalizationFactor

/-!
# Comparing transports after localization

A localized arrow admitting vertical factorization and cancellation can
be compared to the chosen transport by testing in the destination fibre.
This only needs invertibility of weak comparisons after applying the test.
-/

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Opposite
open CategoryTheory.Localization.Construction

universe u v w t a c

namespace CategoryTheory.Pseudofunctor.Grothendieck

variable {S : Type u} [Category.{v} S] {F : LocallyDiscrete S ⥤ᵖ Cat.{w, t}}
    {W : MorphismProperty (Grothendieck F)} (hw : W.IsInvertedBy (forget F))
    {D : Type a} [Category.{c} D]

private def indices (D : Type a) [Category.{c} D] :
    (FormalCoproduct.{v} Dᵒᵖ)ᵒᵖ ⥤ (Type v)ᵒᵖ where
  obj X := op X.unop.I
  map f := Quiver.Hom.op (↾f.unop.f)

local notation "P" => lift (forget F) hw

private lemma index_map {b : S} (T : F.obj ⟨b⟩ ⥤ D)
    (hT : W.IsInvertedBy (fibreTest T)) {X Y : Grothendieck F}
    (h : W.Q.obj X ⟶ W.Q.obj Y) (g : Y.base ⟶ b) :
    ((lift (fibreTest T) hT).map h).unop.f g = (P).map h ≫ g := by
  have e : lift (fibreTest T) hT ⋙ indices D = P ⋙ (yoneda.obj b).rightOp := by
    apply uniq
    rw [← CategoryTheory.Functor.assoc, fac, ← CategoryTheory.Functor.assoc, fac]
    rfl
  have q := CategoryTheory.Functor.congr_hom e h
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id] at q
  exact ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop q) g

private lemma transport_component {X Y : Grothendieck F} (T : F.obj ⟨Y.base⟩ ⥤ D)
    (hT : W.IsInvertedBy (fibreTest T)) (g : X.base ⟶ Y.base) :
    IsIso (((lift (fibreTest T) hT).map (W.Q.map (X.transportHom g))).unop.φ (𝟙 Y.base)) := by
  rw [lift_map_Q]
  have hi := comparison_transportHom_isIso X g (𝟙 Y.base)
  exact Iso.isIso_hom (T.mapIso (@asIso _ _ _ _ _ hi)).op

variable {X Y : Grothendieck F} (h : W.Q.obj X ⟶ W.Q.obj Y)

private lemma test_iso (T : F.obj ⟨Y.base⟩ ⥤ D)
    (hT : W.IsInvertedBy (fibreTest T))
    (l : W.Q.obj Y ⟶ W.Q.obj (X.transport ((P).map h)))
    (hl : (P).map l = 𝟙 Y.base) (el : h ≫ l = W.Q.map (X.transportHom ((P).map h)))
    (k : W.Q.obj (X.transport ((P).map h)) ⟶ W.Q.obj Y)
    (hk : (P).map k = 𝟙 Y.base) (lk : l ≫ k = 𝟙 _) :
    Nonempty (T.obj (X.transport ((P).map h)).fiber ≅ T.obj Y.fiber) := by
  let Z := X.transport ((P).map h)
  let d := W.Q.map (X.transportHom ((P).map h))
  let J := lift (fibreTest T) hT
  let i : (J.obj (W.Q.obj Z)).unop.I := 𝟙 Y.base
  let j : (J.obj (W.Q.obj Y)).unop.I := 𝟙 Y.base
  have li : (J.map l).unop.f i = j :=
    (index_map hw T hT (X := Y) (Y := Z) l i).trans (by erw [hl, Category.id_comp])
  have kj : (J.map k).unop.f j = i :=
    (index_map hw T hT (X := Z) (Y := Y) k j).trans (by erw [hk, Category.id_comp])
  have hj : (J.map l).unop ≫ (J.map h).unop = (J.map d).unop := by
    rw [← unop_comp, ← CategoryTheory.Functor.map_comp, el]
  have hj' : (J.map k).unop ≫ (J.map l).unop = 𝟙 _ := by
    rw [← unop_comp, ← CategoryTheory.Functor.map_comp, lk, CategoryTheory.Functor.map_id,
      unop_id]
  have hd : IsIso ((J.map d).unop.φ i) := transport_component (X := X) (Y := Y) T hT _
  have hi := FormalCoproduct.isIso_component_of_retract _ _ _ _ hj hj' i (li ▸ kj)
  have iso : Nonempty ((J.obj (W.Q.obj Z)).unop.obj i ≅ (J.obj (W.Q.obj Y)).unop.obj j) :=
    ⟨@asIso _ _ _ _ _ hi ≪≫ eqToIso (congrArg _ li)⟩
  obtain ⟨a⟩ := iso
  let u := Cat.Hom.toNatIso (F.mapId ⟨Y.base⟩)
  exact ⟨(T.mapIso (u.app Z.fiber)).symm ≪≫ a.unop.symm ≪≫
    T.mapIso (u.app Y.fiber)⟩

/-- Suppose weak maps have invertible base and weak vertical comparisons
over all further arrows. If `h` divides the chosen transport by a vertical
map and cancels vertical endomorphisms fixing it, then the target and the
transport have isomorphic images under any target-fibre test whose family
inverts weak maps. -/
public lemma localized_test_iso
    (hv : ∀ ⦃A B : Grothendieck F⦄ (f : A ⟶ B), W f →
      ∀ ⦃b : S⦄ (g : B.base ⟶ b), W (vertical (comparison f g)))
    (he : ∃ l : W.Q.obj Y ⟶ W.Q.obj (X.transport ((P).map h)),
      (P).map l = 𝟙 Y.base ∧ h ≫ l = W.Q.map (X.transportHom ((P).map h)))
    (hc : ∀ u : W.Q.obj Y ⟶ W.Q.obj Y, (P).map u = 𝟙 Y.base → h ≫ u = h → u = 𝟙 _)
    (T : F.obj ⟨Y.base⟩ ⥤ D) (hT : W.IsInvertedBy (fibreTest T)) :
    Nonempty (T.obj (X.transport ((P).map h)).fiber ≅ T.obj Y.fiber) := by
  obtain ⟨l, hl, el⟩ := he
  obtain ⟨k, hk, ek⟩ := localization_factor hw hv (X := X) (Y := Y) h
  apply test_iso hw h T hT l hl el k hk
  apply hc
  · erw [CategoryTheory.Functor.map_comp, hl, hk, Category.id_comp]
  · erw [← Category.assoc, el, ← ek]

end CategoryTheory.Pseudofunctor.Grothendieck
