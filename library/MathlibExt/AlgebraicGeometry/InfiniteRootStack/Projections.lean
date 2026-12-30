/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.InfiniteRootStack.Effectivity

/-!
# Projections from the stack of compatible families

Evaluating a family at a level commutes strictly with pullback. The family's own link gives
the invertible modification identifying its two projections along a divisibility relation.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open DenominatorRootStacks DeligneFaltingsSheaves FiniteRootTowers EtaleMonoidInverseImage
open scoped Pseudofunctor.StrongTrans

universe u
variable {X : Scheme.{u}} [∀ (T Z : Scheme.{u}) (f : T ⟶ Z), HasInverseImage f]
  {I : NativeDFImages.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf X} {D : Structure A}
  {R : FiniteModels I D} (K : GlobalTower I D R)

/-- Evaluation at a finite level, as a native strong transformation of stacks. -/
def familyProjection (n : Exponent) : Hom (familyStack K) (R n).stack where
  app a := (FamilyDiagram.eval (B := stackDiagram K a.as.unop) n).toCatHom
  naturality _ := Iso.refl _
  naturality_naturality {a b f g} η := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext P
    let l := ((R n).stack.toPseudofunctor.map₂ η).toNatTrans.app (P.obj n)
    exact (Category.comp_id l).trans (Category.id_comp l).symm
  naturality_id a := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext P
    let l := ((R n).stack.toPseudofunctor.mapId a).hom.toNatTrans.app (P.obj n)
    change 𝟙 _ ≫ l = l ≫ 𝟙 _ ≫ 𝟙 _
    simp
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext P
    let l := ((R n).stack.toPseudofunctor.mapComp f g).hom.toNatTrans.app (P.obj n)
    change 𝟙 _ ≫ l = l ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
      ((R n).stack.toPseudofunctor.map g).toFunctor.map (𝟙 _) ≫ 𝟙 _
    simp

attribute [local instance] nativeModificationCategory

/-- The comparison between the `n`th evaluation and the restriction of the `m`th evaluation. -/
def familyLinks {n m : Exponent} (h : n.val ∣ m.val) (T : Over X) :
    FamilyDiagram.eval (B := stackDiagram K T) n ≅ FamilyDiagram.eval m ⋙
      component (K.transition n m h) T := by
  have fibres : IsGroupoid ((stackDiagram K T).cat n) := (R n).stack.isGroupoid T
  exact NatIso.ofComponents (fun P ↦ @asIso _ _ _ _ (P.link h) (fibres.all_isIso _))
    (fun p ↦ p.comm h)

/-- The links commute with pullback, hence give an invertible modification of projections. -/
def familyCompatibility {n m : Exponent} (h : n.val ∣ m.val) :
    familyProjection K n ≅ Pseudofunctor.StrongTrans.vcomp (familyProjection K m)
      (K.transition n m h) := by
  refine Pseudofunctor.StrongTrans.isoMk (fun a ↦ Cat.Hom.isoMk (familyLinks K h a.as.unop)) ?_
  intro a b f
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext P
  let t := K.transition n m h
  let e := (Cat.Hom.toNatIso (t.naturality f)).app (P.obj m)
  let l := (baseMap (R n).stack f).map (P.link h)
  change (l ≫ e.inv) ≫ 𝟙 _ ≫ (t.app b).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ e.hom ≫ 𝟙 _ = 𝟙 _ ≫ l
  simp

end MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots
