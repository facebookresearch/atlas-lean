/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexCoefficientSequenceRows
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Original degreewise splittings earn coefficient short exactness

Each original degree row comes with its actual native splitting.
An additive coefficient maps that splitting by the native map
construction. Original pointwise maps then supply monicity, epicity
and exactness for the degreewise assembled sequence. Native complex
short exactness completes the original global sequence. No global
coefficient exactness or coherent global splitting is assumed.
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
  (S : ShortComplex (J ⥤ HomologicalComplex D c))

local notation "R" => (Functor.whiskeringRight J D E).obj H
local notation "A" => (S.map functorToComplexOfFunctors).map (R.mapHomologicalComplex c)
local notation "Q" j i =>
  (S.map ((evaluation J (HomologicalComplex D c)).obj j)).map (eval D c i)

/-- Native additive mapping retains the actual supplied original degree-row splitting. -/
def coefficient_originalDegreeSplitting
    (h : ∀ j : J, ∀ i : ι, (Q j i).Splitting) (j : J) (i : ι) :
    ((Q j i).map H).Splitting :=
  (h j i).map H

/-- Actual original mapped degree-row splittings earn their native short exactness. -/
theorem coefficient_originalDegreeShortExact_of_splitting
    (h : ∀ j : J, ∀ i : ι, (Q j i).Splitting) (j : J) (i : ι) :
    ((Q j i).map H).ShortExact :=
  (coefficient_originalDegreeSplitting H S h j i).shortExact

/-- Actual supplied degreewise splittings earn short exactness of the coefficient assembly. -/
theorem coefficient_ofFunctorShortComplex_shortExact_of_degreeSplittings
    (h : ∀ j : J, ∀ i : ι, (Q j i).Splitting) : A.ShortExact := by
  apply shortExact_of_degreewise_shortExact A
  intro i
  have hrows : ∀ j : J, ((A.map (eval (J ⥤ E) c i)).map
      ((evaluation J E).obj j)).ShortExact := by
    intro j
    simpa only [coefficient_ofFunctorShortComplex_eval] using
      coefficient_originalDegreeShortExact_of_splitting H S h j i
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.exact_iff_evaluations _).mpr
    intro j
    exact (hrows j).exact
  · apply (NatTrans.mono_iff_mono_app _).mpr
    intro j
    exact (hrows j).mono_f
  · apply (NatTrans.epi_iff_epi_app _).mpr
    intro j
    exact (hrows j).epi_g

/-- Actual degreewise splittings of the original row earn assembled short exactness
before mapping. -/
theorem ofFunctorShortComplex_shortExact_of_degreeSplittings
    (h : ∀ j : J, ∀ i : ι, (Q j i).Splitting) :
    (S.map functorToComplexOfFunctors).ShortExact := by
  simpa only [] using
    coefficient_ofFunctorShortComplex_shortExact_of_degreeSplittings (𝟭 D) S h

end HomologicalComplex
