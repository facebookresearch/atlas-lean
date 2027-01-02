/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Transport in a categorical fibre

A strictly commuting square of functors induces a functor between their fibres over compatible
objects. Its action on a displayed frame is just the image of the frame, with its endpoints
identified using the square and the equality of the base objects.
-/

@[expose] public section

namespace MathlibExt.CategoryTheory.FramedFibre

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe v₁ v₂ v₃ w₁ w₂ w₃ u₁ u₂ u₃ t₁ t₂ t₃
variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {X : Type t₁} {Y : Type t₂} {Z : Type t₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
  [Category.{w₁} X] [Category.{w₂} Y] [Category.{w₃} Z]

/-- The fibre of a functor over an object, displayed by invertible frames. -/
abbrev Fibre (L : A ⥤ X) (x : X) :=
  CategoricalPullback L ((Functor.const (Discrete PUnit.{1})).obj x)

variable {L : A ⥤ X} {M : B ⥤ Y} {N : C ⥤ Z} {x : X} {y : Y} {z : Z}

/-- The functor on fibres induced by a strictly commuting square. -/
def map (I : A ⥤ B) (S : X ⥤ Y) (w : I ⋙ M = L ⋙ S) (h : S.obj x = y) :
    Fibre L x ⥤ Fibre M y where
  obj P := ⟨I.obj P.fst, P.snd,
    eqToIso (CategoryTheory.Functor.congr_obj w P.fst) ≪≫ S.mapIso P.iso ≪≫ eqToIso h⟩
  map {P Q} e :=
    { fst := I.map e.fst
      snd := e.snd
      w := by
        have he : L.map e.fst ≫ Q.iso.hom = P.iso.hom := e.w.trans (Category.comp_id _)
        have hw := (eqToHom w).naturality e.fst
        simp only [eqToHom_app, Functor.comp_map] at hw
        change M.map (I.map e.fst) ≫ eqToHom (Functor.congr_obj w Q.fst) ≫
          S.map Q.iso.hom ≫ eqToHom h =
          (eqToHom (Functor.congr_obj w P.fst) ≫ S.map P.iso.hom ≫ eqToHom h) ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, hw, Category.assoc, ← Category.assoc (S.map _),
          ← S.map_comp, he] }
  map_id _ := CategoricalPullback.hom_ext (I.map_id _) rfl
  map_comp e f := CategoricalPullback.hom_ext (I.map_comp e.fst f.fst) rfl

/-- Transport around an identity square is isomorphic to the identity on the fibre. -/
def mapId (L : A ⥤ X) (x : X) : map (L := L) (M := L) (x := x) (𝟭 _) (𝟭 _) rfl rfl ≅ 𝟭 _ :=
  NatIso.ofComponents (fun P ↦ CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
    change L.map (𝟙 _) ≫ P.iso.hom = (𝟙 _ ≫ P.iso.hom ≫ 𝟙 _) ≫ 𝟙 _
    simp)) (by
      intro P Q e
      apply CategoricalPullback.hom_ext
      · exact (Category.comp_id e.fst).trans (Category.id_comp e.fst).symm
      · exact (Category.comp_id e.snd).trans (Category.id_comp e.snd).symm)

/-- Transport along successive squares agrees with transport around their outer rectangle. -/
def mapComp (I : A ⥤ B) (S : X ⥤ Y) (J : B ⥤ C) (T : Y ⥤ Z)
    (w : I ⋙ M = L ⋙ S) (v : J ⋙ N = M ⋙ T) (wv : (I ⋙ J) ⋙ N = L ⋙ (S ⋙ T))
    (h : S.obj x = y) (k : T.obj y = z) (hk : (S ⋙ T).obj x = z) :
    map I S w h ⋙ map J T v k ≅ map (I ⋙ J) (S ⋙ T) wv hk :=
  NatIso.ofComponents (fun P ↦ CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
    change N.map (𝟙 _) ≫ eqToHom (Functor.congr_obj wv P.fst) ≫
      T.map (S.map P.iso.hom) ≫ eqToHom hk =
      (eqToHom (Functor.congr_obj v (I.obj P.fst)) ≫
        T.map (eqToHom (Functor.congr_obj w P.fst) ≫ S.map P.iso.hom ≫ eqToHom h) ≫
          eqToHom k) ≫ 𝟙 _
    simp only [Functor.map_id, Category.id_comp, Category.comp_id, Functor.map_comp, eqToHom_map,
      Category.assoc, eqToHom_trans, eqToHom_trans_assoc])) (by
        intro P Q e
        apply CategoricalPullback.hom_ext
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Composition of fibre maps when the composite functors are supplied with identifications
rather than written as literal composites. -/
def mapCompOfEq (I : A ⥤ B) (S : X ⥤ Y) (J : B ⥤ C) (T : Y ⥤ Z) (K : A ⥤ C) (U : X ⥤ Z)
    (eK : I ⋙ J = K) (eU : S ⋙ T = U)
    (w : I ⋙ M = L ⋙ S) (v : J ⋙ N = M ⋙ T) (wv : K ⋙ N = L ⋙ U)
    (h : S.obj x = y) (k : T.obj y = z) (hk : U.obj x = z) :
    map I S w h ⋙ map J T v k ≅ map K U wv hk := by
  subst K U
  exact mapComp I S J T w v wv h k hk

end MathlibExt.CategoryTheory.FramedFibre
