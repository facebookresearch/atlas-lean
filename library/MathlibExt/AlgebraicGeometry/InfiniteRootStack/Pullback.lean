/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.InfiniteRootStack.Coordinates

/-!
# Pullback of compatible families

Pseudonaturality of each stack transition supplies the base-change square. Naturality of the
unit and composition modifications ensures that pulling back a family preserves its equations.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open GeneralStackGeometry DenominatorRootStacks DeligneFaltingsSheaves FiniteRootTowers
open EtaleMonoidInverseImage
open scoped Pseudofunctor.StrongTrans

universe u
variable {X : Scheme.{u}}
variable {a b : LocallyDiscrete (Over X)ᵒᵖ} {S S' S'' : RelativeStack X}

attribute [local instance] nativeModificationCategory

/-- Pullback at one finite stage. -/
abbrev baseMap (S : RelativeStack X) (f : a ⟶ b) := (S.toPseudofunctor.map f).toFunctor

/-- The transition-then-pullback form of the pseudonaturality square. -/
abbrev baseSquare (t : Hom S S') (f : a ⟶ b) := (Cat.Hom.toNatIso (t.naturality f)).symm

private lemma square_mod {t t' : Hom S S'} (e : t ≅ t') (f : a ⟶ b) (x : S.Fibre a.as.unop) :
    (baseSquare t f).hom.app x ≫ (componentIso e b.as.unop).hom.app ((baseMap S f).obj x) =
      (baseMap S' f).map ((componentIso e a.as.unop).hom.app x) ≫ (baseSquare t' f).hom.app x := by
  have H := congrArg (fun k ↦ k.toNatTrans.app x) (e.hom.as.naturality f)
  exact ((Cat.Hom.toNatIso (t.naturality f)).app x).inv_comp_eq.mpr
    ((((Cat.Hom.toNatIso (t'.naturality f)).app x).eq_comp_inv.mpr H).trans (Category.assoc _ _ _))

private lemma square_id (f : a ⟶ b) (x : S.Fibre a.as.unop) :
    (baseSquare (Pseudofunctor.StrongTrans.id S.toPseudofunctor) f).hom.app x = 𝟙 _ :=
  Category.id_comp _

private lemma square_vcomp (t : Hom S S') (t' : Hom S' S'') (f : a ⟶ b)
    (x : S.Fibre a.as.unop) :
    (baseSquare (Pseudofunctor.StrongTrans.vcomp t t') f).hom.app x =
      (baseSquare t' f).hom.app ((t.app a).toFunctor.obj x) ≫
        (t'.app b).toFunctor.map ((baseSquare t f).hom.app x) := by
  change (((𝟙 _ ≫ (t'.naturality f).inv.toNatTrans.app ((t.app a).toFunctor.obj x)) ≫ 𝟙 _) ≫
    (t'.app b).toFunctor.map ((t.naturality f).inv.toNatTrans.app x)) ≫ 𝟙 _ = _
  simp

variable [∀ (T Z : Scheme.{u}) (f : T ⟶ Z), HasInverseImage f]
  {I : NativeDFImages.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf X} {D : Structure A}
  {R : FiniteModels I D} (K : GlobalTower I D R)

/-- A parameter map acts on all the stack-coordinate fibres of the tower. -/
def baseChange (f : a ⟶ b) : (stackDiagram K a.as.unop).Change (stackDiagram K b.as.unop) where
  app n := baseMap (R n).stack f
  square h := baseSquare (K.transition _ _ h) f
  unit n x := by
    have h := square_mod (K.identity n) f x
    rw [square_id] at h
    exact h.trans (Category.comp_id _)
  comp {n m k} h j x := by
    have w := square_mod (K.composition n m k h j) f x
    rw [square_vcomp] at w
    exact (Category.assoc _ _ _).symm.trans w

/-- Base change along the identity is isomorphic to the identity, level by level. -/
def familyMapId (a : LocallyDiscrete (Over X)ᵒᵖ) :
    (baseChange K (𝟙 a)).mapFamily ≅ 𝟭 _ := by
  refine NatIso.ofComponents (fun P ↦ FamilyDiagram.familyIso
    (fun n ↦ (Cat.Hom.toNatIso ((R n).stack.toPseudofunctor.mapId a)).app (P.obj n)) ?_) ?_
  · intro n m h
    let t := K.transition n m h
    let d := (Cat.Hom.toNatIso ((R n).stack.toPseudofunctor.mapId a)).hom
    let e := (Cat.Hom.toNatIso ((R m).stack.toPseudofunctor.mapId a)).app (P.obj m)
    change d.app _ ≫ P.link h = ((baseMap (R n).stack (𝟙 a)).map (P.link h) ≫
      (t.naturality (𝟙 a)).inv.toNatTrans.app (P.obj m)) ≫ (t.app a).toFunctor.map e.hom
    rw [Pseudofunctor.StrongTrans.naturality_id_inv_app, Category.assoc, Category.assoc]
    have cancel := ((t.app a).toFunctor.mapIso e).inv_hom_id
    erw [show (t.app a).toFunctor.map e.inv ≫ (t.app a).toFunctor.map e.hom = 𝟙 _ from cancel,
      Category.comp_id]
    exact (d.naturality (P.link h)).symm
  · intro P Q f
    apply FamilyDiagram.Arrow.ext
    funext n
    exact (Cat.Hom.toNatIso ((R n).stack.toPseudofunctor.mapId a)).hom.naturality (f.app n)

variable {c : LocallyDiscrete (Over X)ᵒᵖ}

/-- Pullback along a composite is identified with successive pullback by the compositors of
the finite stacks. -/
def familyMapComp (f : a ⟶ b) (g : b ⟶ c) :
    (baseChange K (f ≫ g)).mapFamily ≅ (baseChange K f).mapFamily ⋙ (baseChange K g).mapFamily := by
  refine NatIso.ofComponents (fun P ↦ FamilyDiagram.familyIso
    (fun n ↦ (Cat.Hom.toNatIso ((R n).stack.toPseudofunctor.mapComp f g)).app (P.obj n)) ?_) ?_
  · intro n m h
    let t := K.transition n m h
    let d := (Cat.Hom.toNatIso ((R n).stack.toPseudofunctor.mapComp f g)).hom
    let e := (Cat.Hom.toNatIso ((R m).stack.toPseudofunctor.mapComp f g)).app (P.obj m)
    change d.app _ ≫ (baseMap (R n).stack g).map ((baseMap (R n).stack f).map (P.link h) ≫
        (t.naturality f).inv.toNatTrans.app _) ≫ (t.naturality g).inv.toNatTrans.app _ =
      ((baseMap (R n).stack (f ≫ g)).map (P.link h) ≫ (t.naturality (f ≫ g)).inv.toNatTrans.app _) ≫
        (t.app c).toFunctor.map e.hom
    rw [Pseudofunctor.StrongTrans.naturality_comp_inv_app, Functor.map_comp]
    simp only [Category.assoc]
    have cancel := ((t.app c).toFunctor.mapIso e).inv_hom_id
    erw [show (t.app c).toFunctor.map e.inv ≫ (t.app c).toFunctor.map e.hom = 𝟙 _ from cancel,
      Category.comp_id]
    exact ((reassoc_of% (d.naturality (P.link h))) _).symm
  · intro P Q p
    apply FamilyDiagram.Arrow.ext
    funext n
    exact (Cat.Hom.toNatIso ((R n).stack.toPseudofunctor.mapComp f g)).hom.naturality (p.app n)

/-- The action of a 2-cell on families is the action on every component. -/
def familyMap₂ {f g : a ⟶ b} (η : f ⟶ g) :
    (baseChange K f).mapFamily ⟶ (baseChange K g).mapFamily where
  app P := ⟨fun n ↦ ((R n).stack.toPseudofunctor.map₂ η).toNatTrans.app (P.obj n), by
    obtain rfl := obj_ext_of_isDiscrete η
    rw [Subsingleton.elim η (𝟙 f)]
    intro n m h
    simp only [PrelaxFunctor.map₂_id, Cat.Hom₂.id_app]
    exact (Category.id_comp _).trans
      ((congrArg (_ ≫ ·) (((stackDiagram K b.as.unop).res h).map_id _)).trans
        (Category.comp_id _)).symm⟩
  naturality {P Q} p := FamilyDiagram.Arrow.ext (funext fun n ↦
    ((R n).stack.toPseudofunctor.map₂ η).toNatTrans.naturality (p.app n))

omit [∀ (T Z : Scheme.{u}) (f : T ⟶ Z), HasInverseImage f] in
/-- Two 2-cells into the family category agree if all their components do. -/
private theorem familyCell_ext {E : Cat.{u, u + 1}} {B : FamilyDiagram.{u, u + 1}}
    {F G : E ⟶ Cat.of B.Family} {s t : F ⟶ G}
    (w : ∀ (P : E) n, (s.toNatTrans.app P).app n = (t.toNatTrans.app P).app n) : s = t :=
  Cat.Hom₂.ext (NatTrans.ext (funext fun P ↦ FamilyDiagram.Arrow.ext (funext (w P))))

/-- The pointwise pseudofunctor of compatible families in native stack coordinates. -/
def familyPseudo : Pseudofunctor (LocallyDiscrete (Over X)ᵒᵖ) Cat.{u, u + 1} where
  obj a := Cat.of (stackDiagram K a.as.unop).Family
  map f := (baseChange K f).mapFamily.toCatHom
  map₂ η := (familyMap₂ K η).toCatHom₂
  mapId a := Cat.Hom.isoMk (familyMapId K a)
  mapComp f g := Cat.Hom.isoMk (familyMapComp K f g)
  map₂_id f := by
    exact familyCell_ext fun P n ↦ NatTrans.congr_app
      (congrArg Cat.Hom₂.toNatTrans ((R n).stack.toPseudofunctor.map₂_id f)) (P.obj n)
  map₂_comp η θ := by
    exact familyCell_ext fun P n ↦ NatTrans.congr_app
      (congrArg Cat.Hom₂.toNatTrans ((R n).stack.toPseudofunctor.map₂_comp η θ)) (P.obj n)
  map₂_whisker_left := by
    intro a b c f g h η
    exact familyCell_ext fun P n ↦ NatTrans.congr_app
      (congrArg Cat.Hom₂.toNatTrans ((R n).stack.toPseudofunctor.map₂_whisker_left f η)) (P.obj n)
  map₂_whisker_right η f := by
    exact familyCell_ext fun P n ↦ NatTrans.congr_app
      (congrArg Cat.Hom₂.toNatTrans ((R n).stack.toPseudofunctor.map₂_whisker_right η f)) (P.obj n)
  map₂_associator f g h := by
    exact familyCell_ext fun P n ↦ NatTrans.congr_app
      (congrArg Cat.Hom₂.toNatTrans ((R n).stack.toPseudofunctor.map₂_associator f g h)) (P.obj n)
  map₂_left_unitor f := by
    exact familyCell_ext fun P n ↦ NatTrans.congr_app
      (congrArg Cat.Hom₂.toNatTrans ((R n).stack.toPseudofunctor.map₂_left_unitor f)) (P.obj n)
  map₂_right_unitor f := by
    exact familyCell_ext fun P n ↦ NatTrans.congr_app
      (congrArg Cat.Hom₂.toNatTrans ((R n).stack.toPseudofunctor.map₂_right_unitor f)) (P.obj n)

end MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots
