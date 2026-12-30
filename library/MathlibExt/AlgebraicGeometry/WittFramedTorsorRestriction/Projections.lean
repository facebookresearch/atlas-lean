/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.Fibre
public import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.Components

/-!
# Action and frame projections of a map of fibres

For a composite functor, its fibre remembers both the object before restriction and the
isomorphism after restriction. Transport between fibres respects both projections.
-/

@[expose] public section

namespace MathlibExt.CategoryTheory.FramedFibre

open _root_.CategoryTheory _root_.CategoryTheory.Limits FramePreservingFunctorModels

universe u₁ u₂ u₃ u₄ u₅ u₆ v₁ v₂ v₃ v₄ v₅ v₆
variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄} {X : Type u₅} {Y : Type u₆}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
  [Category.{v₅} X] [Category.{v₆} Y]

/-- Projection from a fibre to the underlying object of a displayed composite functor. -/
abbrev actions (x : X ⥤ A) (r : A ⥤ C) (c : C) :=
  CategoricalPullback.π₁ (x ⋙ r) ((Functor.const (Discrete PUnit.{1})).obj c) ⋙ x

/-- Projection from the fibre to its constant frame target. -/
abbrev target (L : X ⥤ C) (c : C) :=
  CategoricalPullback.π₂ L ((Functor.const (Discrete PUnit.{1})).obj c) ⋙
    (Functor.const (Discrete PUnit.{1})).obj c

/-- The tautological framing of the objects of a fibre. -/
abbrev frame (x : X ⥤ A) (r : A ⥤ C) (c : C) : actions x r c ⋙ r ≅ target (x ⋙ r) c :=
  CatCommSq.iso (CategoricalPullback.π₁ _ _) (CategoricalPullback.π₂ _ _) (x ⋙ r)
    ((Functor.const (Discrete PUnit.{1})).obj c)

variable (x : X ⥤ A) (y : Y ⥤ B) (r : A ⥤ C) (s : B ⥤ D) (i : A ⥤ B) (t : C ⥤ D)
  (I : X ⥤ Y) {c : C} {d : D} (h : t.obj c = d) (w : I ⋙ y ⋙ s = (x ⋙ r) ⋙ t)
  (sq : i ⋙ s ≅ r ⋙ t)

/-- Componentwise compatibility for transport in a categorical fibre; the three endpoint
comparisons can be supplied in the forms used by the ambient geometry. -/
def preserving
    (act : map I t w h ⋙ actions y s d ≅ actions x r c ⋙ i)
    (reg : target (x ⋙ r) c ⋙ t ≅ (Functor.const _).obj d)
    (ident : ∀ F : Fibre (x ⋙ r) c ⥤ Fibre (y ⋙ s) d,
      F ⋙ target (y ⋙ s) d ≅ (Functor.const _).obj d)
    (hact : ∀ P, s.map (act.hom.app P) ≫ sq.hom.app (x.obj P.fst) =
      eqToHom (Functor.congr_obj w P.fst))
    (hreg : ∀ P, reg.hom.app P = eqToHom h)
    (hident : ∀ P, (ident (map I t w h)).hom.app P = 𝟙 d) :
    FrameMap i r s t sq (actions x r c) (actions y s d) (target (x ⋙ r) c) (target (y ⋙ s) d)
      ((Functor.const _).obj d) (frame x r c) (frame y s d) reg ident := by
  refine FrameMap.ofComponents (map I t w h) act ?_
  intro P
  rw [hident, hreg]
  change (eqToHom (Functor.congr_obj w P.fst) ≫ t.map P.iso.hom ≫ eqToHom h) ≫ 𝟙 d =
    s.map (act.hom.app P) ≫ sq.hom.app (x.obj P.fst) ≫ t.map P.iso.hom ≫ eqToHom h
  rw [Category.comp_id, ← hact P]
  exact Category.assoc _ _ _

/-- Transport on fibres with the endpoint comparisons given by equality of functors. -/
def preservingEq (hs : i ⋙ s = r ⋙ t)
    (ha : map I t w h ⋙ actions y s d = actions x r c ⋙ i)
    (reg : target (x ⋙ r) c ⋙ t ≅ (Functor.const _).obj d)
    (ident : ∀ F : Fibre (x ⋙ r) c ⥤ Fibre (y ⋙ s) d,
      F ⋙ target (y ⋙ s) d ≅ (Functor.const _).obj d)
    (hreg : ∀ P, reg.hom.app P = eqToHom h)
    (hident : ∀ P, (ident (map I t w h)).hom.app P = 𝟙 d) :
    FrameMap i r s t (eqToIso hs) (actions x r c) (actions y s d) (target (x ⋙ r) c)
      (target (y ⋙ s) d) ((Functor.const _).obj d) (frame x r c) (frame y s d) reg ident :=
  preserving x y r s i t I h w (eqToIso hs) (eqToIso ha) reg ident (fun P ↦ by
    simp only [eqToIso.hom, eqToHom_app, eqToHom_map]
    exact eqToHom_trans _ _) hreg hident

/-- The regular target is transported by the same endpoint identification at each object. -/
def regularTargets (L : X ⥤ C) (t : C ⥤ D) {c : C} {d : D} (e : t.obj c ≅ d) :
    target L c ⋙ t ≅ (Functor.const _).obj d :=
  Functor.constComp (Fibre L c) c t ≪≫ (Functor.const _).mapIso e

/-- The regular comparison is characterized by its common component. -/
theorem regularTargets_eq (L : X ⥤ C) (t : C ⥤ D) {c : C} {d : D} (e : t.obj c ≅ d)
    (v : target L c ⋙ t ≅ (Functor.const _).obj d) (hv : ∀ P, v.hom.app P = e.hom) :
    regularTargets L t e = v := by
  apply Iso.ext
  apply NatTrans.ext
  funext P
  exact (Category.id_comp e.hom).trans (hv P).symm

/-- The frame target of any functor into a fibre is constant. -/
def identifyTargets {L : X ⥤ C} {M : Y ⥤ D} {c : C} {d : D} (F : Fibre L c ⥤ Fibre M d) :
    F ⋙ target M d ≅ (Functor.const _).obj d := Iso.refl _

/-- The full frame-preservation witness for an equality square with constant regular target. -/
def transport (hs : i ⋙ s = r ⋙ t) (ha : map I t w h ⋙ actions y s d = actions x r c ⋙ i)
    (e : t.obj c ≅ d) (he : e.hom = eqToHom h) :
    FrameMap i r s t (eqToIso hs) (actions x r c) (actions y s d) (target (x ⋙ r) c)
      (target (y ⋙ s) d) ((Functor.const _).obj d) (frame x r c) (frame y s d)
      (regularTargets (x ⋙ r) t e) identifyTargets :=
  preservingEq x y r s i t I h w hs ha (regularTargets (x ⋙ r) t e) identifyTargets
    (fun _ ↦ (Category.id_comp e.hom).trans he) (fun _ ↦ rfl)

end MathlibExt.CategoryTheory.FramedFibre
