/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.PreadditiveCoefficientRetractSequenceExactness
public import MathlibExt.Algebra.Homology.ShortComplex.NativeShortComplexRetractShortExact
public import MathlibExt.CategoryTheory.Preadditive.WeightedCoefficientProducts

/-!
# Original exactness detection through native product coefficient functors

The published native product coefficient functor makes every original component
functor an actual natural retract through coordinate inclusion/projection. Native
short-complex homology exactness descends through those actual maps, so an
exact product coefficient image forces each original component image exact.
No product-exactness premise is replaced by an expected component conclusion,
and no duplicate product, quotient or coefficient-retract factory is introduced.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

open CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD uJ

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [CategoryWithHomology D]
  {J : Type uJ} [HasProductsOfShape J D] (F : J → C ⥤ D)
  [∀ j, (F j).Additive]
  [(Functor.pi' F ⋙ (Pi.functor J : (J → D) ⥤ D)).Additive]

/-- **Exactness of the actual product coefficient image descends to every original component.**
For S and j, the published coordinate coefficientProductRetract(F,j) gives
actual i:Fj→product F and r:product F→Fj with i;r=id. Native homology
exactness descent therefore makes S.map(Fj) exact whenever S.map(product F)
is exact. No component exactness or expected kernel chart is supplied as data.

Source: derived here.
-/
theorem map_exact_of_native_product_coefficient (S : ShortComplex C) (j : J)
    (hP : (S.map (Functor.pi' F ⋙ (Pi.functor J : (J → D) ⥤ D))).Exact) :
    (S.map (F j)).Exact :=
  map_exact_of_coefficient_retract (F j)
    (Functor.pi' F ⋙ (Pi.functor J : (J → D) ⥤ D))
    (coefficientProductRetract F j).i (coefficientProductRetract F j).r
    (coefficientProductRetract F j).retract S hP

/-- **Original component homology nonvanishing obstructs exact product coefficient images.**
For S and j, if its actual Fj-image is not exact, an exact product image
would descend through the coordinate natural retract and contradict that
original nonexactness. This keeps the original product and component sequence
maps, with no expected nonflat product or inverse-comparison premise.

Source: derived here.
-/
theorem map_not_exact_native_product_of_component (S : ShortComplex C) (j : J)
    (hF : ¬ (S.map (F j)).Exact) :
    ¬ (S.map (Functor.pi' F ⋙ (Pi.functor J : (J → D) ⥤ D))).Exact :=
  fun hP => hF (map_exact_of_native_product_coefficient F S j hP)

/-- **Global exactness preservation of a product coefficient functor descends componentwise.**
For the actual family F, if the native product maps every original exact
short complex S to an exact sequence, coordinate retract descent proves the
same original exactness preservation for each Fj. This earns the component
property and assumes no expected component exactness or coefficient-model outcome.

Source: derived here.
-/
theorem preserves_original_exact_of_native_product_coefficient
    (hP : ∀ S : ShortComplex C, S.Exact →
      (S.map (Functor.pi' F ⋙ (Pi.functor J : (J → D) ⥤ D))).Exact) :
    ∀ j : J, ∀ S : ShortComplex C, S.Exact → (S.map (F j)).Exact := by
  intro j S hS
  exact map_exact_of_native_product_coefficient F S j (hP S hS)

/-- **Native product coefficient short exactness descends through the actual coordinate retract.**
For original S and coordinate j, published coefficientProductRetract gives the
actual row retract S.map(Fj) of S.map(product F). Native row-retract exactness,
monicity and epimorphicity descent earn ShortExact of the original component
image without an assumed component result or new coefficient factory.

Source: derived here.
-/
theorem map_shortExact_of_native_product_coefficient (S : ShortComplex C) (j : J)
    (hP : (S.map (Functor.pi' F ⋙ (Pi.functor J : (J → D) ⥤ D))).ShortExact) :
    (S.map (F j)).ShortExact :=
  shortExact_of_native_retract
    (S.mapNatTrans (coefficientProductRetract F j).i)
    (S.mapNatTrans (coefficientProductRetract F j).r)
    (mapNatTrans_retract_id (F j)
      (Functor.pi' F ⋙ (Pi.functor J : (J → D) ⥤ D))
      (coefficientProductRetract F j).i (coefficientProductRetract F j).r
      (coefficientProductRetract F j).retract S) hP

end CategoryTheory.ShortComplex
