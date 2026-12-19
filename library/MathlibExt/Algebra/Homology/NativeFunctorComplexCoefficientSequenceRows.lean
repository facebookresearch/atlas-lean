/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexExactAssembly
public import MathlibExt.Algebra.Homology.NativeFunctorComplexAssemblyAdditive
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Actual coefficient rows of intrinsic complex sequences

An additive coefficient acts by native whiskering and
mapHomologicalComplex. Original twofold sequence evaluation gives the
actual coefficient-mapped degree row. Native degreewise complex
exactness and original functor-category exactness then characterize
the mapped sequence without global coefficient exactness or any
claim that homology functors are exact.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uE vE uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {ι : Type uI} {c : ComplexShape ι}
  (H : D ⥤ E) [H.Additive]

local notation "R" => (Functor.whiskeringRight J D E).obj H

/-- Actual coefficient mapping retains the original degree and diagram row of a sequence. -/
theorem coefficient_ofFunctorShortComplex_eval
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (i : ι) (j : J) :
    (((S.map functorToComplexOfFunctors).map (R.mapHomologicalComplex c)).map
        (eval (J ⥤ E) c i)).map ((evaluation J E).obj j) =
      ((S.map ((evaluation J (HomologicalComplex D c)).obj j)).map
        (eval D c i)).map H := by
  rfl

/-- Actual coefficient mapping retains the first original degree-map component of a sequence. -/
theorem coefficient_ofFunctorShortComplex_f
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (i : ι) (j : J) :
    ((((S.map functorToComplexOfFunctors).map (R.mapHomologicalComplex c)).f.f i).app j) =
      H.map ((S.f.app j).f i) := rfl

/-- Actual coefficient mapping retains the second original degree-map component of a sequence. -/
theorem coefficient_ofFunctorShortComplex_g
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (i : ι) (j : J) :
    ((((S.map functorToComplexOfFunctors).map (R.mapHomologicalComplex c)).g.f i).app j) =
      H.map ((S.g.app j).f i) := rfl

/--
Original coefficient-mapped degree rows characterize intrinsic
exactness of the actual assembled coefficient sequence.
-/
theorem coefficient_ofFunctorShortComplex_exact_iff
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) :
    ((S.map functorToComplexOfFunctors).map (R.mapHomologicalComplex c)).Exact ↔
      ∀ j : J, ∀ i : ι,
        (((S.map ((evaluation J (HomologicalComplex D c)).obj j)).map
          (eval D c i)).map H).Exact := by
  rw [exact_iff_degreewise_exact]
  simp only [ShortComplex.exact_iff_evaluations, coefficient_ofFunctorShortComplex_eval]
  exact forall_comm

/-- Actual pointwise coefficient rows earn intrinsic exactness of the mapped assembled sequence. -/
theorem coefficient_ofFunctorShortComplex_exact_of_components
    (S : ShortComplex (J ⥤ HomologicalComplex D c))
    (h : ∀ j : J, ∀ i : ι,
      (((S.map ((evaluation J (HomologicalComplex D c)).obj j)).map
        (eval D c i)).map H).Exact) :
    ((S.map functorToComplexOfFunctors).map (R.mapHomologicalComplex c)).Exact :=
  (coefficient_ofFunctorShortComplex_exact_iff H S).mpr h

/--
Failure in an actual original coefficient-mapped degree row obstructs
intrinsic exactness of the assembled mapped sequence.
-/
theorem coefficient_ofFunctorShortComplex_not_exact_of_component
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (j : J) (i : ι)
    (h : ¬ (((S.map ((evaluation J (HomologicalComplex D c)).obj j)).map
      (eval D c i)).map H).Exact) :
    ¬ ((S.map functorToComplexOfFunctors).map (R.mapHomologicalComplex c)).Exact := by
  intro hs
  exact h ((coefficient_ofFunctorShortComplex_exact_iff H S).mp hs j i)

end HomologicalComplex
