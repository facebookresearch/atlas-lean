/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexEquivalence
public import Mathlib.Algebra.Homology.Additive

/-!
# Actual additive structure of native functor-complex assembly

The original assembly and native forward functor act componentwise on
morphisms. Native pointwise addition therefore gives their actual
additive dictionaries. No extra coefficient factory or homology
preservation claim is introduced.
-/

@[expose] public section

set_option autoImplicit false

universe uJ vJ uD vD uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {ι : Type uI} {c : ComplexShape ι}

/-- Original degreewise assembly retains addition of actual natural family morphisms. -/
instance functorToComplexOfFunctors_additive :
    (functorToComplexOfFunctors (J := J) (D := D) (c := c)).Additive where
  map_add := by
    intro F G a b
    apply hom_ext
    intro i
    apply NatTrans.ext
    funext j
    rfl

/-- The existing native forward functor retains original complex-map addition componentwise. -/
instance complexOfFunctorsToFunctorToComplex_additive :
    (complexOfFunctorsToFunctorToComplex (T := J) (V := D) (c := c)).Additive where
  map_add := by
    intro K L a b
    apply NatTrans.ext
    funext j
    apply hom_ext
    intro i
    rfl

/-- Native assembly retains zero of the actual original family map. -/
theorem ofFunctorMap_zero {F G : J ⥤ HomologicalComplex D c} :
    ofFunctorMap (0 : F ⟶ G) = 0 := rfl

/-- Native assembly retains the actual sum of original family maps. -/
theorem ofFunctorMap_add {F G : J ⥤ HomologicalComplex D c} (a b : F ⟶ G) :
    ofFunctorMap (a + b) = ofFunctorMap a + ofFunctorMap b := rfl

/-- Native assembly retains original differences of natural family maps. -/
theorem ofFunctorMap_sub {F G : J ⥤ HomologicalComplex D c} (a b : F ⟶ G) :
    ofFunctorMap (a - b) = ofFunctorMap a - ofFunctorMap b := rfl

end HomologicalComplex
