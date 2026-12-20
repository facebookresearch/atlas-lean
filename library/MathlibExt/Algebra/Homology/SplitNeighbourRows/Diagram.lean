/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Choice

/-!
# Diagrams of endpoint-aware split-neighbour models

Actual row data at every object give a model functor. Natural transformations of the
original diagrams induce model transformations, and independent row choices compare
by a native natural isomorphism. The diagram category is arbitrary.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w uA vA

namespace HomologicalComplex.NeighbourSplitRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι}
  {A : Type uA} [Category.{vA} A]
  (J : A ⥤ HomologicalComplex C c) (R : ∀ X, NeighbourSplitRows (J.obj X))

/-- An original diagram with actual endpoint-aware rows gives a functor of graded models. -/
def modelFunctor : A ⥤ HomologicalComplex C c where
  obj X := (zeroDifferentialFunctor c).obj (R X).H
  map {X Y} f := (R X).modelMap (R Y) (J.map f)
  map_id X := by rw [J.map_id, (R X).modelMap_id]
  map_comp {X Y Z} f g := by
    rw [J.map_comp, (R X).modelMap_comp (R Y) (R Z)]

/-- Every original diagram arrow has its concrete model readout. -/
lemma modelFunctor_map {X Y : A} (f : X ⟶ Y) :
    (modelFunctor J R).map f = (R X).modelMap (R Y) (J.map f) := rfl

/-- Additive original diagrams give additive model functors. -/
instance modelFunctor_additive [Preadditive A] [J.Additive] :
    (modelFunctor J R).Additive where
  map_add {X Y} {f g} := by
    change (R X).modelMap (R Y) (J.map (f + g)) =
      (R X).modelMap (R Y) (J.map f) + (R X).modelMap (R Y) (J.map g)
    rw [J.map_add, modelMap_add]

variable {J} {J' J'' : A ⥤ HomologicalComplex C c}
  (S : ∀ X, NeighbourSplitRows (J'.obj X)) (T : ∀ X, NeighbourSplitRows (J''.obj X))

/-- An original natural transformation gives its componentwise model transformation. -/
def modelNatTrans (α : J ⟶ J') : modelFunctor J R ⟶ modelFunctor J' S where
  app X := (R X).modelMap (S X) (α.app X)
  naturality {X Y} f := by
    change (R X).modelMap (R Y) (J.map f) ≫ (R Y).modelMap (S Y) (α.app Y) =
      (R X).modelMap (S X) (α.app X) ≫ (S X).modelMap (S Y) (J'.map f)
    rw [← (R X).modelMap_comp (R Y) (S Y),
      ← (R X).modelMap_comp (S X) (S Y)]
    exact congrArg ((R X).modelMap (S Y)) (α.naturality f)

/-- Model transformation components are the original component readouts. -/
lemma modelNatTrans_app (α : J ⟶ J') (X : A) :
    (modelNatTrans R S α).app X = (R X).modelMap (S X) (α.app X) := rfl

/-- Original identity transformations give identity model transformations. -/
lemma modelNatTrans_id : modelNatTrans R R (𝟙 J) = 𝟙 (modelFunctor J R) := by
  apply NatTrans.ext
  funext X
  exact (R X).modelMap_id

/-- Original natural-transformation composition is retained by model readout. -/
lemma modelNatTrans_comp (α : J ⟶ J') (β : J' ⟶ J'') :
    modelNatTrans R T (α ≫ β) = modelNatTrans R S α ≫ modelNatTrans S T β := by
  apply NatTrans.ext
  funext X
  exact (R X).modelMap_comp (S X) (T X) (α.app X) (β.app X)

variable (S' T' : ∀ X, NeighbourSplitRows (J.obj X))

/-- Two endpoint-aware row families on one diagram compare by a native natural isomorphism. -/
def choiceNatIso : modelFunctor J R ≅ modelFunctor J S' :=
  NatIso.ofComponents (fun X => (R X).comparison (S' X)) (by
    intro X Y f
    exact ((R X).modelMap_choice_square (S' X) (R Y) (S' Y) (J.map f)).symm)

/-- The choice transformation retains its concrete identity readout at every object. -/
lemma choiceNatIso_hom_app (X : A) :
    (choiceNatIso R S').hom.app X = ((R X).comparison (S' X)).hom := rfl

/-- Choice of a row family compared to itself is the identity natural isomorphism. -/
lemma choiceNatIso_self : choiceNatIso R R = Iso.refl (modelFunctor J R) := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  exact congrArg Iso.hom ((R X).comparison_refl)

/-- Three row families give the same composite choice natural isomorphism. -/
lemma choiceNatIso_cocycle :
    choiceNatIso R S' ≪≫ choiceNatIso S' T' = choiceNatIso R T' := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  exact congrArg Iso.hom ((R X).comparison_cocycle (S' X) (T' X))

end HomologicalComplex.NeighbourSplitRows
