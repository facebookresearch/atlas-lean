/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexDegreeSplittingShortExact

/-!
# Actual original coefficient degree rows characterize short exactness

Native complex short exactness reduces to each degree. Original
functor-category evaluation then detects exactness, monicity and
epicity of the actual coefficient row. This yields a complete
intrinsic criterion in the original two indices and independent
obstructions for a first or last map, without a global coefficient
exactness premise.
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
  ((S.map ((evaluation J (HomologicalComplex D c)).obj j)).map (eval D c i)).map H

/-- Actual original coefficient degree rows characterize assembled intrinsic short exactness. -/
theorem coefficient_ofFunctorShortComplex_shortExact_iff :
    A.ShortExact ↔ ∀ j : J, ∀ i : ι, (Q j i).ShortExact := by
  constructor
  · intro h j i
    have hdegree : (A.map (eval (J ⥤ E) c i)).ShortExact :=
      (shortExact_iff_degreewise_shortExact A).mp h i
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · simpa only [coefficient_ofFunctorShortComplex_eval] using
        (CategoryTheory.ShortComplex.exact_iff_evaluations _).mp hdegree.exact j
    · letI := hdegree.mono_f
      simpa only [coefficient_ofFunctorShortComplex_f] using
        (inferInstance : Mono (((A.map (eval (J ⥤ E) c i)).f).app j))
    · letI := hdegree.epi_g
      simpa only [coefficient_ofFunctorShortComplex_g] using
        (inferInstance : Epi (((A.map (eval (J ⥤ E) c i)).g).app j))
  · intro h
    apply shortExact_of_degreewise_shortExact A
    intro i
    have hrows : ∀ j : J, ((A.map (eval (J ⥤ E) c i)).map
        ((evaluation J E).obj j)).ShortExact := by
      intro j
      simpa only [coefficient_ofFunctorShortComplex_eval] using h j i
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · exact (CategoryTheory.ShortComplex.exact_iff_evaluations _).mpr
        (fun j => (hrows j).exact)
    · exact (NatTrans.mono_iff_mono_app _).mpr (fun j => (hrows j).mono_f)
    · exact (NatTrans.epi_iff_epi_app _).mpr (fun j => (hrows j).epi_g)

/-- Original exact coefficient rows and actual first and last component properties
earn short exactness. -/
theorem coefficient_ofFunctorShortComplex_shortExact_of_components
    (hex : ∀ j : J, ∀ i : ι, (Q j i).Exact)
    (hm : ∀ j : J, ∀ i : ι, Mono (H.map ((S.f.app j).f i)))
    (he : ∀ j : J, ∀ i : ι, Epi (H.map ((S.g.app j).f i))) : A.ShortExact := by
  apply (coefficient_ofFunctorShortComplex_shortExact_iff H S).mpr
  intro j i
  exact { exact := hex j i, mono_f := hm j i, epi_g := he j i }

/-- Failure of monicity in an actual original first component obstructs intrinsic
short exactness. -/
theorem coefficient_ofFunctorShortComplex_not_shortExact_of_first_component
    (j : J) (i : ι) (hm : ¬ Mono (H.map ((S.f.app j).f i))) : ¬ A.ShortExact := by
  intro h
  exact hm ((coefficient_ofFunctorShortComplex_shortExact_iff H S).mp h j i).mono_f

/-- Failure of epicity in an actual original last component obstructs intrinsic short exactness. -/
theorem coefficient_ofFunctorShortComplex_not_shortExact_of_last_component
    (j : J) (i : ι) (he : ¬ Epi (H.map ((S.g.app j).f i))) : ¬ A.ShortExact := by
  intro h
  exact he ((coefficient_ofFunctorShortComplex_shortExact_iff H S).mp h j i).epi_g

end HomologicalComplex
