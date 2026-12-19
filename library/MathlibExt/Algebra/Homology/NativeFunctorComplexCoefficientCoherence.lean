/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexEquivalence
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Original additive coefficients commute with complex assembly

Use native mapHomologicalComplex and whiskeringRight for an additive
coefficient. Actual objects, differentials and original morphisms agree
before and after assembly. These are original row identities, with no
preservation of homology assumed and no new coefficient-map factory.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uE vE uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  {ι : Type uI} {c : ComplexShape ι}
  (H : D ⥤ E) [H.Additive]

local notation "R" => (Functor.whiskeringRight J D E).obj H

/-- Native coefficient mapping of the actual assembled complex agrees with component mapping. -/
theorem mapHomologicalComplex_ofFunctor (F : J ⥤ HomologicalComplex D c) :
    (R.mapHomologicalComplex c).obj (ofFunctor F) =
      ofFunctor (F ⋙ H.mapHomologicalComplex c) := by
  rfl

/-- Actual additive coefficients retain every original assembled morphism. -/
theorem mapHomologicalComplex_ofFunctorMap
    {F G : J ⥤ HomologicalComplex D c} (a : F ⟶ G) :
    (R.mapHomologicalComplex c).map (ofFunctorMap a) =
      ofFunctorMap (whiskerRight a (H.mapHomologicalComplex c)) := by
  rfl

/-- The original mapped degree functor evaluates to the actual coefficient image. -/
theorem map_ofFunctor_X_obj (F : J ⥤ HomologicalComplex D c) (i : ι) (j : J) :
    (((R.mapHomologicalComplex c).obj (ofFunctor F)).X i).obj j =
      H.obj ((F.obj j).X i) := rfl

/-- Every mapped assembled differential is the actual image of the original differential. -/
theorem map_ofFunctor_d_app (F : J ⥤ HomologicalComplex D c) (i k : ι) (j : J) :
    (((R.mapHomologicalComplex c).obj (ofFunctor F)).d i k).app j =
      H.map ((F.obj j).d i k) := rfl

/-- Native coefficient mapping retains each original complex-valued natural component. -/
theorem map_ofFunctorMap_f_app {F G : J ⥤ HomologicalComplex D c}
    (a : F ⟶ G) (i : ι) (j : J) :
    (((R.mapHomologicalComplex c).map (ofFunctorMap a)).f i).app j =
      H.map ((a.app j).f i) := rfl

/-- The mapped original complex unit is still the actual component identity. -/
theorem map_functorComplexUnitIso_hom_f_app
    (K : HomologicalComplex (J ⥤ D) c) (i : ι) (j : J) :
    (((R.mapHomologicalComplex c).map (functorComplexUnitIso K).hom).f i).app j =
      𝟙 (H.obj ((K.X i).obj j)) := by
  change H.map (𝟙 ((K.X i).obj j)) = 𝟙 _
  exact H.map_id _

/-- The mapped original complex unit inverse retains the same identity component. -/
theorem map_functorComplexUnitIso_inv_f_app
    (K : HomologicalComplex (J ⥤ D) c) (i : ι) (j : J) :
    (((R.mapHomologicalComplex c).map (functorComplexUnitIso K).inv).f i).app j =
      𝟙 (H.obj ((K.X i).obj j)) := by
  change H.map (𝟙 ((K.X i).obj j)) = 𝟙 _
  exact H.map_id _

end HomologicalComplex
