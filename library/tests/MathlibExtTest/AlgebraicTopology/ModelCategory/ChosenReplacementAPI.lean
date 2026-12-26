/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import MathlibExt.AlgebraicTopology.ModelCategory.ChosenReplacementHomComparison
public import MathlibExt.AlgebraicTopology.ModelCategory.ChosenReplacementQuillenCriterion

/-!
# Clients of the specified cofibrant and fibrant replacements

The two replacement records are independent. These clients retain their complete
projected functors, original unit and counit words, both Hom directions, and
representatives of arbitrary localized morphisms.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe uC uD vC vD

open CategoryTheory HomotopicalAlgebra
open ChosenReplacementDerivedAdjunction ChosenReplacementCoherence
open ChosenReplacementHomComparison

namespace MathlibExtTest.ChosenReplacementAPI

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]
  {D : Type uD} [Category.{vD} D] [ModelCategory D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [adj.IsQuillenAdjunction]
  (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := D))

example {X Y : C} (f : X ⟶ Y) [WeakEquivalence f]
    [IsCofibrant X] [IsCofibrant Y] : WeakEquivalence (L.map f) :=
  Adjunction.IsQuillenAdjunction.map_weakEquivalence_of_cofibrant (adj := adj) f

example {X Y : D} (f : X ⟶ Y) [WeakEquivalence f]
    [IsFibrant X] [IsFibrant Y] : WeakEquivalence (R.map f) :=
  Adjunction.IsQuillenAdjunction.map_weakEquivalence_of_fibrant (adj := adj) f

example : projection C ⋙ left adj q = q.Q ⋙ L ⋙ projection D :=
  left_projection adj q

example : projection D ⋙ right adj r = r.R ⋙ R ⋙ projection C :=
  right_projection adj r

example : adj.IsQuillenEquivalence ↔
    (∀ X : C, weakEquivalences C
      (adj.unit.app (q.Q.obj X) ≫ R.map (r.r.app (L.obj (q.Q.obj X))))) ∧
    (∀ Y : D, weakEquivalences D
      (L.map (q.q.app (R.obj (r.R.obj Y))) ≫ adj.counit.app (r.R.obj Y))) :=
  ChosenReplacementQuillenCriterion.isQuillenEquivalence_iff_original_words adj q r

example : adj.IsQuillenEquivalence ↔
    IsIso (chosenAdjunction adj q r).unit ∧ IsIso (chosenAdjunction adj q r).counit :=
  ChosenReplacementQuillenCriterion.isQuillenEquivalence_iff_derived_unit_counit adj q r

example : adj.IsQuillenEquivalence ↔ (right adj r).IsEquivalence :=
  ChosenReplacementQuillenCriterion.isQuillenEquivalence_iff_derived_right adj q r

example {X Y : C} (f : X ⟶ Y) :
    (left adj q).map ((projection C).map f) =
      eqToHom (Functor.congr_obj (left_projection adj q) X) ≫
        (projection D).map (L.map (q.Q.map f)) ≫
          eqToHom (Functor.congr_obj (left_projection adj q) Y).symm :=
  left_map adj q f

example {X Y : D} (f : X ⟶ Y) :
    (right adj r).map ((projection D).map f) =
      eqToHom (Functor.congr_obj (right_projection adj r) X) ≫
        (projection C).map (R.map (r.R.map f)) ≫
          eqToHom (Functor.congr_obj (right_projection adj r) Y).symm :=
  right_map adj r f

example (X : C) : LeftHomotopyRel (q.Q.map (q.q.app X)) (q.q.app (q.Q.obj X)) :=
  q_iterate_leftHomotopy q X

example (Y : D) : RightHomotopyRel (r.R.map (r.r.app Y)) (r.r.app (r.R.obj Y)) :=
  r_iterate_rightHomotopy r Y

example (X : C) : (left adj q).map ((projection C).map (q.q.app X)) =
    (leftComparison adj q).app (q.Q.obj X) ≫
      eqToHom (Functor.congr_obj (left_projection adj q) X).symm := left_map_q adj q X

example (Y : D) : (right adj r).map ((projection D).map (r.r.app Y)) =
    eqToHom (Functor.congr_obj (right_projection adj r) Y) ≫
      (rightComparison adj r).app (r.R.obj Y) := right_map_r adj r Y

example (X : C) : (chosenAdjunction adj q r).unit.app ((projection C).obj X) ≫
      (right adj r).map (eqToHom (Functor.congr_obj (left_projection adj q) X) ≫
        (projection D).map (L.map (q.q.app X))) =
    (projection C).map (adj.unit.app X ≫ R.map (r.r.app (L.obj X))) ≫
      eqToHom (Functor.congr_obj (right_projection adj r) (L.obj X)).symm :=
  unit_original_word adj q r X

example (Y : D) : (left adj q).map ((projection C).map (R.map (r.r.app Y)) ≫
      eqToHom (Functor.congr_obj (right_projection adj r) Y).symm) ≫
      (chosenAdjunction adj q r).counit.app ((projection D).obj Y) =
    eqToHom (Functor.congr_obj (left_projection adj q) (R.obj Y)) ≫
      (projection D).map (L.map (q.q.app (R.obj Y)) ≫ adj.counit.app Y) :=
  counit_original_word adj q r Y

example (X : C) : (chosenAdjunction adj q r).unit.app ((projection C).obj X) =
    (sourceReplacementIso q X).inv ≫ (projection C).map
      (adj.unit.app (q.Q.obj X) ≫ R.map (r.r.app (L.obj (q.Q.obj X)))) ≫
      eqToHom (unit_original_target_eq adj q r X).symm :=
  unit_original_inverse adj q r X

example (Y : D) : (chosenAdjunction adj q r).counit.app ((projection D).obj Y) =
    eqToHom (counit_original_source_eq adj q r Y) ≫ (projection D).map
      (L.map (q.q.app (R.obj (r.R.obj Y))) ≫ adj.counit.app (r.R.obj Y)) ≫
        (targetReplacementIso r Y).inv := counit_original_inverse adj q r Y

example {X Y : (weakEquivalences C).Localization} (f : X ⟶ Y) :
    f ≫ (chosenAdjunction adj q r).unit.app Y =
      (chosenAdjunction adj q r).unit.app X ≫ (right adj r).map ((left adj q).map f) :=
  (chosenAdjunction adj q r).unit.naturality f

example {X Y : (weakEquivalences D).Localization} (f : X ⟶ Y) :
    (left adj q).map ((right adj r).map f) ≫ (chosenAdjunction adj q r).counit.app Y =
      (chosenAdjunction adj q r).counit.app X ≫ f :=
  (chosenAdjunction adj q r).counit.naturality f

example (X : (weakEquivalences C).Localization) :
    (left adj q).map ((chosenAdjunction adj q r).unit.app X) ≫
      (chosenAdjunction adj q r).counit.app ((left adj q).obj X) = 𝟙 ((left adj q).obj X) :=
  (chosenAdjunction adj q r).left_triangle_components X

example (Y : (weakEquivalences D).Localization) :
    (chosenAdjunction adj q r).unit.app ((right adj r).obj Y) ≫
      (right adj r).map ((chosenAdjunction adj q r).counit.app Y) = 𝟙 ((right adj r).obj Y) :=
  (chosenAdjunction adj q r).right_triangle_components Y

example (X : C) (Y : D)
    (f : L.obj (q.Q.obj X) ⟶ r.R.obj Y) :
    (chosenAdjunction adj q r).homEquiv ((projection C).obj X) ((projection D).obj Y)
        (eqToHom (Functor.congr_obj (left_projection adj q) X) ≫
          (projection D).map f ≫ (targetReplacementIso r Y).inv) =
      (sourceReplacementIso q X).inv ≫
        (projection C).map (adj.homEquiv (q.Q.obj X) (r.R.obj Y) f) ≫
          eqToHom (Functor.congr_obj (right_projection adj r) Y).symm :=
  homEquiv_replacement_map adj q r X Y f

example (X : C) (Y : D)
    (g : q.Q.obj X ⟶ R.obj (r.R.obj Y)) :
    ((chosenAdjunction adj q r).homEquiv ((projection C).obj X) ((projection D).obj Y)).symm
        ((sourceReplacementIso q X).inv ≫ (projection C).map g ≫
          eqToHom (Functor.congr_obj (right_projection adj r) Y).symm) =
      eqToHom (Functor.congr_obj (left_projection adj q) X) ≫
        (projection D).map ((adj.homEquiv (q.Q.obj X) (r.R.obj Y)).symm g) ≫
          (targetReplacementIso r Y).inv :=
  homEquiv_replacement_map_symm adj q r X Y g

example (X : C) (Y : D)
    (k : (left adj q).obj ((projection C).obj X) ⟶ (projection D).obj Y) :
    ∃ f : L.obj (q.Q.obj X) ⟶ r.R.obj Y,
      k = eqToHom (Functor.congr_obj (left_projection adj q) X) ≫
          (projection D).map f ≫ (targetReplacementIso r Y).inv ∧
        (chosenAdjunction adj q r).homEquiv ((projection C).obj X) ((projection D).obj Y) k =
          (sourceReplacementIso q X).inv ≫
            (projection C).map (adj.homEquiv (q.Q.obj X) (r.R.obj Y) f) ≫
              eqToHom (Functor.congr_obj (right_projection adj r) Y).symm :=
  homEquiv_all_left adj q r X Y k

example (X : C) (Y : D)
    (k : (projection C).obj X ⟶ (right adj r).obj ((projection D).obj Y)) :
    ∃ g : q.Q.obj X ⟶ R.obj (r.R.obj Y),
      k = (sourceReplacementIso q X).inv ≫ (projection C).map g ≫
          eqToHom (Functor.congr_obj (right_projection adj r) Y).symm ∧
        ((chosenAdjunction adj q r).homEquiv
            ((projection C).obj X) ((projection D).obj Y)).symm k =
          eqToHom (Functor.congr_obj (left_projection adj q) X) ≫
            (projection D).map ((adj.homEquiv (q.Q.obj X) (r.R.obj Y)).symm g) ≫
              (targetReplacementIso r Y).inv :=
  homEquiv_all_right adj q r X Y k

end MathlibExtTest.ChosenReplacementAPI
