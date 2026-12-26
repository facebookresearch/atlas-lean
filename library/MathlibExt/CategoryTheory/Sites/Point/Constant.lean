/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Limits.Connected

@[expose] public section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w u' v'
namespace CategoryTheory.GrothendieckTopology.Point
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (Φ : Point.{w} J) {A : Type u'} [Category.{v'} A] [HasColimitsOfSize.{w, w} A]

/-- The genuine constant-presheaf fiber is the same coefficient object,
using the actual original neighborhood colimit and its connectedness. -/
def constantPresheafFiberIso (M : A) :
    Φ.presheafFiber.obj ((Functor.const Cᵒᵖ).obj M) ≅ M := by
  let P := (Functor.const Cᵒᵖ).obj M
  let e : ((Functor.Elements.π Φ.fiber).op ⋙ P) ≅
      (Functor.const Φ.fiber.Elementsᵒᵖ).obj M :=
    NatIso.ofComponents (fun _ => Iso.refl M) (by intros; simp [P])
  exact (Φ.isColimitPresheafFiberCocone P).coconePointsIsoOfNatIso
    (isColimitConstCocone Φ.fiber.Elementsᵒᵖ M) e

/-- Every original constant generator maps to its literal coefficient. -/
theorem toPresheafFiber_constantPresheafFiberIso_hom (M : A) (X : C)
    (x : Φ.fiber.obj X) :
    Φ.toPresheafFiber X x ((Functor.const Cᵒᵖ).obj M) ≫
      (Φ.constantPresheafFiberIso M).hom = 𝟙 M := by
  let P := (Functor.const Cᵒᵖ).obj M
  let e : ((Functor.Elements.π Φ.fiber).op ⋙ P) ≅
      (Functor.const Φ.fiber.Elementsᵒᵖ).obj M :=
    NatIso.ofComponents (fun _ => Iso.refl M) (by intros; simp [P])
  have h := IsColimit.comp_coconePointsIsoOfNatIso_hom
    (Φ.isColimitPresheafFiberCocone P)
    (isColimitConstCocone Φ.fiber.Elementsᵒᵖ M) e
    (op (Φ.fiber.elementsMk X x))
  have h' : Φ.toPresheafFiber X x ((Functor.const Cᵒᵖ).obj M) ≫
      (Φ.constantPresheafFiberIso M).hom = 𝟙 M ≫ 𝟙 M := by
    simpa only [e, P, constantPresheafFiberIso, presheafFiberCocone, constCocone,
      NatIso.ofComponents_hom_app, Iso.refl_hom, NatTrans.id_app, Functor.const_obj_obj] using h
  exact h'.trans (_root_.CategoryTheory.Category.id_comp (𝟙 M))

/-- The inverse is the actual leg at any original neighborhood and point. -/
theorem constantPresheafFiberIso_inv (M : A) (X : C) (x : Φ.fiber.obj X) :
    (Φ.constantPresheafFiberIso M).inv =
      Φ.toPresheafFiber X x ((Functor.const Cᵒᵖ).obj M) := by
  apply (cancel_mono (Φ.constantPresheafFiberIso M).hom).mp
  rw [Iso.inv_hom_id, toPresheafFiber_constantPresheafFiberIso_hom]

/-- Every actual coefficient map commutes with the same fiber isomorphism. -/
theorem constantPresheafFiberIso_naturality {M N : A} (f : M ⟶ N) :
    Φ.presheafFiber.map ((Functor.const Cᵒᵖ).map f) ≫
      (Φ.constantPresheafFiberIso N).hom =
        (Φ.constantPresheafFiberIso M).hom ≫ f := by
  apply Φ.presheafFiber_hom_ext
  intro X x
  rw [← Category.assoc, Φ.toPresheafFiber_naturality, Category.assoc,
    toPresheafFiber_constantPresheafFiberIso_hom,
    ← Category.assoc, toPresheafFiber_constantPresheafFiberIso_hom]
  simp

end CategoryTheory.GrothendieckTopology.Point

end

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w u' v'
namespace CategoryTheory.GrothendieckTopology.Point
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (Φ : Point.{w} J) {A : Type u'} [Category.{v'} A]
variable [HasColimitsOfSize.{w, w} A] [HasLimitsOfSize.{w, w} A] [HasSheafify J A]

/-- The actual sheafified constant coefficient has its literal original fiber. -/
def constantSheafFiberIso (M : A) :
    Φ.sheafFiber.obj ((constantSheaf J A).obj M) ≅ M :=
  (Φ.presheafToSheafCompSheafFiberIso A).app ((Functor.const Cᵒᵖ).obj M) ≪≫
    Φ.constantPresheafFiberIso M

/-- The genuine sheafification unit carries every constant generator to its
original coefficient, at every actual neighborhood and point. -/
theorem toPresheafFiber_toSheafify_constantSheafFiberIso (M : A) (X : C)
    (x : Φ.fiber.obj X) :
    (CategoryTheory.toSheafify J ((Functor.const Cᵒᵖ).obj M)).app (op X) ≫
      Φ.toPresheafFiber X x (((constantSheaf J A).obj M).obj) ≫
        (Φ.constantSheafFiberIso M).hom = 𝟙 M := by
  let P := (Functor.const Cᵒᵖ).obj M
  let e := (Φ.presheafToSheafCompSheafFiberIso A).app P
  have hunit : Φ.presheafFiber.map (CategoryTheory.toSheafify J P) ≫ e.hom = 𝟙 _ :=
    e.inv_hom_id
  have hn := Φ.toPresheafFiber_naturality (CategoryTheory.toSheafify J P) X x
  change (CategoryTheory.toSheafify J P).app (op X) ≫ Φ.toPresheafFiber X x (((constantSheaf J A).obj M).obj) ≫
    e.hom ≫ (Φ.constantPresheafFiberIso M).hom = _
  have hc := congrArg (fun a => a ≫ e.hom ≫ (Φ.constantPresheafFiberIso M).hom) hn.symm
  calc
    _ = ((CategoryTheory.toSheafify J P).app (op X) ≫
        Φ.toPresheafFiber X x (((constantSheaf J A).obj M).obj)) ≫
          e.hom ≫ (Φ.constantPresheafFiberIso M).hom :=
      (_root_.CategoryTheory.Category.assoc _ _ _).symm
    _ = (Φ.toPresheafFiber X x P ≫ Φ.presheafFiber.map
        (CategoryTheory.toSheafify J P)) ≫ e.hom ≫ (Φ.constantPresheafFiberIso M).hom := hc
    _ = Φ.toPresheafFiber X x P ≫
        (Φ.presheafFiber.map (CategoryTheory.toSheafify J P) ≫ e.hom) ≫
          (Φ.constantPresheafFiberIso M).hom := by
      exact (_root_.CategoryTheory.Category.assoc _ _ _).trans
        (congrArg (fun a => Φ.toPresheafFiber X x P ≫ a)
          (_root_.CategoryTheory.Category.assoc _ _ _).symm)
    _ = Φ.toPresheafFiber X x P ≫ 𝟙 _ ≫ (Φ.constantPresheafFiberIso M).hom :=
      congrArg (fun a => Φ.toPresheafFiber X x P ≫ a ≫
        (Φ.constantPresheafFiberIso M).hom) hunit
    _ = Φ.toPresheafFiber X x P ≫ (Φ.constantPresheafFiberIso M).hom :=
      congrArg (fun a => Φ.toPresheafFiber X x P ≫ a)
        (_root_.CategoryTheory.Category.id_comp _)
    _ = 𝟙 M := Φ.toPresheafFiber_constantPresheafFiberIso_hom M X x

/-- The inverse is the actual sheafified constant generator at every original point. -/
theorem constantSheafFiberIso_inv (M : A) (X : C) (x : Φ.fiber.obj X) :
    (Φ.constantSheafFiberIso M).inv =
      (CategoryTheory.toSheafify J ((Functor.const Cᵒᵖ).obj M)).app (op X) ≫
        Φ.toPresheafFiber X x (((constantSheaf J A).obj M).obj) := by
  apply (cancel_mono (Φ.constantSheafFiberIso M).hom).mp
  exact (Φ.constantSheafFiberIso M).inv_hom_id.trans
    ((Φ.toPresheafFiber_toSheafify_constantSheafFiberIso M X x).symm.trans
      (_root_.CategoryTheory.Category.assoc _ _ _).symm)

/-- Every original coefficient map preserves the same sheaf fiber comparison. -/
theorem constantSheafFiberIso_naturality {M N : A} (f : M ⟶ N) :
    Φ.sheafFiber.map ((constantSheaf J A).map f) ≫
      (Φ.constantSheafFiberIso N).hom =
        (Φ.constantSheafFiberIso M).hom ≫ f := by
  have h := (Φ.presheafToSheafCompSheafFiberIso A).hom.naturality
    ((Functor.const Cᵒᵖ).map f)
  dsimp only [constantSheafFiberIso, Iso.trans_hom]
  change Φ.sheafFiber.map ((constantSheaf J A).map f) ≫
      ((Φ.presheafToSheafCompSheafFiberIso A).app ((Functor.const Cᵒᵖ).obj N)).hom ≫
        (Φ.constantPresheafFiberIso N).hom = _
  have hp := Φ.constantPresheafFiberIso_naturality f
  exact (_root_.CategoryTheory.Category.assoc _ _ _).symm.trans
    ((congrArg (fun a => a ≫ (Φ.constantPresheafFiberIso N).hom) h).trans
      ((_root_.CategoryTheory.Category.assoc _ _ _).trans
        ((congrArg (fun a =>
          ((Φ.presheafToSheafCompSheafFiberIso A).app ((Functor.const Cᵒᵖ).obj M)).hom ≫ a) hp).trans
          (_root_.CategoryTheory.Category.assoc _ _ _).symm)))

end CategoryTheory.GrothendieckTopology.Point

end

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w u' v'
namespace CategoryTheory.GrothendieckTopology.Point
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Φ Ψ : Point.{w} J} {A : Type u'} [Category.{v'} A]
variable [HasColimitsOfSize.{w, w} A]

/-- Every actual point map preserves the literal constant-presheaf coefficient. -/
theorem constantPresheafFiberIso_point_naturality (f : Φ ⟶ Ψ) (M : A) :
    f.presheafFiber.app ((Functor.const Cᵒᵖ).obj M) ≫
      (Φ.constantPresheafFiberIso M).hom = (Ψ.constantPresheafFiberIso M).hom := by
  apply Ψ.presheafFiber_hom_ext
  intro X x
  have h : Ψ.toPresheafFiber X x ((Functor.const Cᵒᵖ).obj M) ≫
      f.presheafFiber.app ((Functor.const Cᵒᵖ).obj M) =
        Φ.toPresheafFiber X (f.hom.app X x) ((Functor.const Cᵒᵖ).obj M) := by
    simp only [Hom.presheafFiber_app, toPresheafFiber_presheafFiberDesc]
  exact (_root_.CategoryTheory.Category.assoc _ _ _).symm.trans
    ((congrArg (fun a => a ≫ (Φ.constantPresheafFiberIso M).hom) h).trans
      ((Φ.toPresheafFiber_constantPresheafFiberIso_hom M X (f.hom.app X x)).trans
        (Ψ.toPresheafFiber_constantPresheafFiberIso_hom M X x).symm))

variable [HasLimitsOfSize.{w, w} A] [HasSheafify J A]

/-- The actual sheafified constant fiber comparison is independent of the
chosen original point, through its genuine induced fiber map. -/
theorem constantSheafFiberIso_point_naturality (f : Φ ⟶ Ψ) (M : A) :
    f.sheafFiber.app ((constantSheaf J A).obj M) ≫
      (Φ.constantSheafFiberIso M).hom = (Ψ.constantSheafFiberIso M).hom := by
  let P := (Functor.const Cᵒᵖ).obj M
  let eΦ := (Φ.presheafToSheafCompSheafFiberIso A).app P
  let eΨ := (Ψ.presheafToSheafCompSheafFiberIso A).app P
  apply (cancel_epi eΨ.inv).mp
  have hn := f.presheafFiber.naturality (CategoryTheory.toSheafify J P)
  change eΨ.inv ≫ f.sheafFiber.app ((constantSheaf J A).obj M) ≫
      (eΦ.hom ≫ (Φ.constantPresheafFiberIso M).hom) =
    eΨ.inv ≫ (eΨ.hom ≫ (Ψ.constantPresheafFiberIso M).hom)
  have hnat : eΨ.inv ≫ f.presheafFiber.app (CategoryTheory.sheafify J P) =
      f.presheafFiber.app P ≫ eΦ.inv := hn
  calc
    _ = (eΨ.inv ≫ f.presheafFiber.app (CategoryTheory.sheafify J P)) ≫
        eΦ.hom ≫ (Φ.constantPresheafFiberIso M).hom :=
      (_root_.CategoryTheory.Category.assoc _ _ _).symm
    _ = (f.presheafFiber.app P ≫ eΦ.inv) ≫ eΦ.hom ≫
        (Φ.constantPresheafFiberIso M).hom :=
      congrArg (fun a => a ≫ eΦ.hom ≫ (Φ.constantPresheafFiberIso M).hom) hnat
    _ = f.presheafFiber.app P ≫ (Φ.constantPresheafFiberIso M).hom := by
      simp only [_root_.CategoryTheory.Category.assoc, Iso.inv_hom_id_assoc]
    _ = (Ψ.constantPresheafFiberIso M).hom := constantPresheafFiberIso_point_naturality f M
    _ = eΨ.inv ≫ eΨ.hom ≫ (Ψ.constantPresheafFiberIso M).hom := by
      simp only [Iso.inv_hom_id_assoc]

end CategoryTheory.GrothendieckTopology.Point

end
