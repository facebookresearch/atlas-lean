/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementChoiceNaturality
import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedHomClassesFromAdjunctions

/-!
# Localized comparison for changed replacement counits

An arbitrary original morphism is mapped by the independently computed word
`q.app X ≫ m ≫ r.app Y` before projection. The test changes the actual counit and
checks the resulting comparison against the new word.
-/

set_option autoImplicit false

noncomputable section

universe u v uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite HomotopicalAlgebra
open ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality
open EnrichedHomClassesFromAdjunctions ReplacementEnrichedHomMap

namespace MathlibExtTest.EnrichedReplacementChoiceNaturality

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]

local notation "γC" => MorphismProperty.Q (weakEquivalences C)
local notation "γV" => MorphismProperty.Q (weakEquivalences V)

variable (d : PointsetData (V := V) (C := C)) (q₁ q₂ : CofibrantReplacementData (C := C))
  (r : FibrantReplacementData (C := C))

local notation "h" => compatibility d

private def localizedWord (q : CofibrantReplacementData (C := C)) {X Y : C} (m : X ⟶ Y) :
    (γV).obj (𝟙_ V) ⟶ ((derived q r h).obj (op ((γC).obj X))).obj ((γC).obj Y) :=
  (γV).map (eHomEquiv V ((q.q.app X ≫ m ≫ r.r.app Y))) ≫ (valueIso q r h X Y).inv

private theorem localizedWord_eq (q : CofibrantReplacementData (C := C)) {X Y : C}
    (m : X ⟶ Y) :
    (γV).map (eHomEquiv V m) ≫ ((originalToDerived q r h).app (op X)).app Y =
      localizedWord d r q m := by
  let input := (γV).map (eHomEquiv V m)
  let changeMap := (γV).map (homMap (V := V) q.q r.r X Y)
  let coord := (valueIso q r h X Y).inv
  change input ≫ (changeMap ≫ coord) = (γV).map (eHomEquiv V ((q.q.app X ≫ m ≫ r.r.app Y))) ≫ coord
  refine (Category.assoc input changeMap coord).symm.trans (congrArg (fun k => k ≫ coord) ?_)
  exact ((γV).map_comp _ _).symm.trans (congrArg (γV).map (homMap_element q.q r.r m))

private theorem word_comparison {X Y : C} (m : X ⟶ Y) :
    localizedWord d r q₁ m ≫
        ((derivedChoiceIso q₁ q₂ r r h).hom.app (op ((γC).obj X))).app ((γC).obj Y) =
      localizedWord d r q₂ m := by
  let input := (γV).map (eHomEquiv V m)
  let changeMap := ((originalToDerived q₁ r h).app (op X)).app Y
  let comparisonMap :=
    ((derivedChoiceIso q₁ q₂ r r h).hom.app (op ((γC).obj X))).app ((γC).obj Y)
  have hsquare := congrArg (fun t => (t.app (op X)).app Y)
    (originalToDerived_choice q₁ q₂ r r h)
  change changeMap ≫ comparisonMap = ((originalToDerived q₂ r h).app (op X)).app Y at hsquare
  calc
    _ = (input ≫ changeMap) ≫ comparisonMap :=
      congrArg (fun k => k ≫ comparisonMap) (localizedWord_eq d r q₁ m).symm
    _ = input ≫ (changeMap ≫ comparisonMap) := Category.assoc _ _ _
    _ = _ := (congrArg (fun k => input ≫ k) hsquare).trans (localizedWord_eq d r q₂ m)

-- Changing the counit by an actual automorphism changes the record when a component differs.
private def twist (a : q₁.Q ≅ q₁.Q) : CofibrantReplacementData (C := C) where
  Q := q₁.Q
  q := a.hom ≫ q₁.q
  q_cofibrant := q₁.q_cofibrant
  q_trivialFibration X := by
    change trivialFibrations C (a.hom.app X ≫ q₁.q.app X)
    exact (trivialFibrations C).comp_mem _ _ (mem_trivialFibrations (a.hom.app X))
      (q₁.q_trivialFibration X)

-- A changed counit and arbitrary original morphism, not the identity point from the earlier test.
example (a : q₁.Q ≅ q₁.Q) {X Y : C} (m : X ⟶ Y)
    (different : a.hom.app X ≫ q₁.q.app X ≠ q₁.q.app X) :
    twist q₁ a ≠ q₁ ∧
      localizedWord d r q₁ m ≫
        ((derivedChoiceIso q₁ (twist q₁ a) r r h).hom.app (op ((γC).obj X))).app ((γC).obj Y) =
      (γV).map (eHomEquiv V (a.hom.app X ≫ q₁.q.app X ≫ m ≫ r.r.app Y)) ≫
        (valueIso (twist q₁ a) r h X Y).inv := by
  refine ⟨?_, (word_comparison d q₁ (twist q₁ a) r m).trans ?_⟩
  · intro he
    have sameCounit : ∀ (left right : CofibrantReplacementData (C := C)),
        left = right → HEq left.q right.q := by
      intro left right eq
      subst right
      rfl
    exact different (congrArg (fun t : q₁.Q ⟶ 𝟭 C => t.app X)
      (eq_of_heq (sameCounit (twist q₁ a) q₁ he)))
  · change (γV).map (eHomEquiv V ((a.hom.app X ≫ q₁.q.app X) ≫ m ≫ r.r.app Y)) ≫ _ = _
    rw [Category.assoc]

#print axioms EnrichedReplacementChoiceNaturality.originalToDerived_choice

end MathlibExtTest.EnrichedReplacementChoiceNaturality
