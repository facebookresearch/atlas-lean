/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Localization.Construction
public import MathlibExt.CategoryTheory.GrothendieckTransport.Transport

/-!
# Factoring a localized arrow through transport

The factorization is stable under composition if we allow an arbitrary
further transport. For the inverse of a weak arrow, change the further
base arrow using the base isomorphism, then invert the vertical comparison.
-/

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Localization.Construction

universe u v w t a c

namespace CategoryTheory.Localization.Construction

/-- On a generator the explicit localization lift acts by the original
functor, by `fac` and the definitional equality on objects. -/
public lemma lift_map_Q {C : Type u} [Category.{v} C] {W : MorphismProperty C}
    {D : Type a} [Category.{c} D] (T : C ⥤ D) (hT : W.IsInvertedBy T)
    {X Y : C} (h : X ⟶ Y) : (lift T hT).map (W.Q.map h) = T.map h := by
  have e := CategoryTheory.Functor.congr_hom (fac T hT) h
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id] at e
  exact e

end CategoryTheory.Localization.Construction

namespace CategoryTheory.Pseudofunctor.Grothendieck

variable {S : Type u} [Category.{v} S] {F : LocallyDiscrete S ⥤ᵖ Cat.{w, t}}
    {W : MorphismProperty (Grothendieck F)} (hw : W.IsInvertedBy (forget F))

local notation "P" => lift (forget F) hw

private def factors : MorphismProperty W.Localization :=
  fun X Y h ↦ ∀ {b : S} (g : Y.as.obj.base ⟶ b),
    ∃ q : X.as.obj.base ⟶ b, q = (P).map h ≫ g ∧
      ∃ k : W.Q.obj (X.as.obj.transport q) ⟶ W.Q.obj (Y.as.obj.transport g),
        (P).map k = 𝟙 b ∧
        h ≫ W.Q.map (Y.as.obj.transportHom g) = W.Q.map (X.as.obj.transportHom q) ≫ k

private instance : (factors hw).IsStableUnderComposition where
  comp_mem {X Y Z} h i hh hi := by
    intro b g
    obtain ⟨q, hq, l, hl, ei⟩ := hi g
    obtain ⟨r, hr, k, hk, eh⟩ := hh q
    refine ⟨r, ?_, k ≫ l, ?_, ?_⟩
    · erw [hr, hq, CategoryTheory.Functor.map_comp, Category.assoc]
    · erw [CategoryTheory.Functor.map_comp, hk, hl, Category.id_comp]
    · erw [Category.assoc, ei, ← Category.assoc, eh, Category.assoc]
      rfl

private lemma factors_map {X Y : Grothendieck F} (h : X ⟶ Y) :
    factors hw (W.Q.map h) := by
  intro b g
  refine ⟨h.base ≫ g, ?_, W.Q.map (vertical (comparison h g)), ?_, ?_⟩
  · erw [lift_map_Q]
    rfl
  · erw [lift_map_Q]
    rfl
  · erw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    exact congrArg W.Q.map (transport_square h g)

variable (hv : ∀ ⦃X Y : Grothendieck F⦄ (h : X ⟶ Y), W h →
    ∀ ⦃b : S⦄ (g : Y.base ⟶ b), W (vertical (comparison h g)))

include hv in
private lemma factors_inv {X Y : Grothendieck F} (h : X ⟶ Y) (hh : W h) :
    factors hw (wInv h hh) := by
  intro b g
  have hb : IsIso h.base := hw h hh
  obtain ⟨q, rfl⟩ : ∃ q : Y.base ⟶ b, h.base ≫ q = g :=
    ⟨inv h.base ≫ g, IsIso.hom_inv_id_assoc _ _⟩
  let k := wIso _ (hv h hh q)
  have eh : W.Q.map h ≫ wInv h hh = 𝟙 _ := (wIso h hh).hom_inv_id
  refine ⟨q, ?_, k.inv, ?_, ?_⟩
  · have e : (P).map (W.Q.map h) = h.base := lift_map_Q _ _ _
    erw [← e, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      show wInv h hh ≫ W.Q.map h = 𝟙 _ from (wIso h hh).inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  · have e : (P).map k.hom = 𝟙 b := lift_map_Q _ _ _
    erw [← cancel_epi ((P).map k.hom), ← CategoryTheory.Functor.map_comp, k.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id, e]
    rfl
  · have : IsIso (W.Q.map h) := W.Q_inverts _ hh
    erw [← cancel_epi (W.Q.map h), ← Category.assoc, eh, Category.id_comp,
      ← Category.assoc, ← CategoryTheory.Functor.map_comp, transport_square,
      CategoryTheory.Functor.map_comp, Category.assoc, k.hom_inv_id, Category.comp_id]
    rfl

include hv in
/-- If weak maps project to isomorphisms and their vertical comparisons
over every further base arrow are weak, any localized arrow factors through
the chosen transport over its projection followed by an arrow over the identity. -/
public lemma localization_factor {X Y : Grothendieck F} (h : W.Q.obj X ⟶ W.Q.obj Y) :
    ∃ k : W.Q.obj (X.transport ((P).map h)) ⟶ W.Q.obj Y,
      (P).map k = 𝟙 Y.base ∧ h = W.Q.map (X.transportHom ((P).map h)) ≫ k := by
  have hh : factors hw h := by
    rw [morphismProperty_eq_top (factors hw) (fun _ _ f ↦ factors_map hw f)
      (fun _ _ f ↦ factors_inv hw hv f)]
    trivial
  obtain ⟨q, hq, k, hk, e⟩ := hh (𝟙 Y.base)
  erw [Category.comp_id] at hq
  subst q
  let u := vertical (F := F) (b := Y.base) ((F.mapId ⟨Y.base⟩).hom.toNatTrans.app Y.fiber)
  refine ⟨k ≫ W.Q.map u, ?_, ?_⟩
  · erw [CategoryTheory.Functor.map_comp, hk, Category.id_comp, lift_map_Q]
    rfl
  · erw [← Category.assoc, ← e, Category.assoc, ← CategoryTheory.Functor.map_comp,
      transportHom_unit, CategoryTheory.Functor.map_id, Category.comp_id]

end CategoryTheory.Pseudofunctor.Grothendieck
