/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PointwiseComplexHomologyDetection
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Native pointwise criteria retain actual mapped coefficient homology

Apply an arbitrary additive coefficient by native whiskeringRight.
Evaluation of the mapped row is the original evaluated row mapped by
that coefficient. Native pointwise criteria therefore detect its actual
homology, exactness and quasi-isomorphisms, without assuming exactness
of the coefficient or identifying mapped homology with its image.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uE vE uI

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (H : D ⥤ E) [H.Additive] {S T : ShortComplex (J ⥤ D)}

local notation "P" => (Functor.whiskeringRight J D E).obj H

/-- Native evaluations detect zero of the original homology map after an additive coefficient. -/
theorem mappedCoefficient_homologyMap_zero_iff (a : S ⟶ T) :
    homologyMap (P.mapShortComplex.map a) = 0 ↔ ∀ j : J,
      homologyMap (H.mapShortComplex.map (((evaluation J D).obj j).mapShortComplex.map a)) = 0 := by
  simpa only [] using homologyMap_eq_zero_iff_evaluations (P.mapShortComplex.map a)

/-- Native pointwise criteria detect monicity of the actual mapped-coefficient homology map. -/
theorem mappedCoefficient_homologyMap_mono_iff (a : S ⟶ T) :
    Mono (homologyMap (P.mapShortComplex.map a)) ↔ ∀ j : J,
      Mono (homologyMap
        (H.mapShortComplex.map (((evaluation J D).obj j).mapShortComplex.map a))) := by
  simpa only [] using mono_homologyMap_iff_evaluations (P.mapShortComplex.map a)

/-- Native pointwise criteria detect epicity of actual mapped-coefficient homology. -/
theorem mappedCoefficient_homologyMap_epi_iff (a : S ⟶ T) :
    Epi (homologyMap (P.mapShortComplex.map a)) ↔ ∀ j : J,
      Epi (homologyMap
        (H.mapShortComplex.map (((evaluation J D).obj j).mapShortComplex.map a))) := by
  simpa only [] using epi_homologyMap_iff_evaluations (P.mapShortComplex.map a)

/-- Native evaluations detect invertibility of actual additive-coefficient homology maps. -/
theorem mappedCoefficient_homologyMap_isIso_iff (a : S ⟶ T) :
    IsIso (homologyMap (P.mapShortComplex.map a)) ↔ ∀ j : J,
      IsIso (homologyMap
        (H.mapShortComplex.map (((evaluation J D).obj j).mapShortComplex.map a))) := by
  simpa only [quasiIso_iff] using quasiIso_iff_evaluation (P.mapShortComplex.map a)

/-- Native evaluations detect exactness of the actual mapped original diagram row. -/
theorem mappedCoefficient_exact_iff_evaluations (S : ShortComplex (J ⥤ D)) :
    (S.map P).Exact ↔ ∀ j : J, ((S.map ((evaluation J D).obj j)).map H).Exact := by
  simpa only [] using exact_iff_evaluations (S.map P)

end CategoryTheory.ShortComplex

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (H : D ⥤ E) [H.Additive] {ι : Type uI} {c : ComplexShape ι}
  {K L : HomologicalComplex (J ⥤ D) c}

local notation "P" => (Functor.whiskeringRight J D E).obj H

/-- Native pointwise evaluation detects actual mapped-complex homology after a coefficient. -/
theorem mappedCoefficient_homologyMap_zero_iff (a : K ⟶ L) (i : ι) :
    homologyMap ((P.mapHomologicalComplex c).map a) i = 0 ↔ ∀ j : J,
      homologyMap ((H.mapHomologicalComplex c).map
        ((((evaluation J D).obj j).mapHomologicalComplex c).map a)) i = 0 := by
  simpa only [] using homologyMap_eq_zero_iff_evaluations ((P.mapHomologicalComplex c).map a) i

/-- Native evaluations detect quasi-isomorphisms of the actual coefficient-mapped complex. -/
theorem mappedCoefficient_quasiIso_iff_evaluations (a : K ⟶ L) :
    QuasiIso ((P.mapHomologicalComplex c).map a) ↔ ∀ j : J,
      QuasiIso ((H.mapHomologicalComplex c).map
        ((((evaluation J D).obj j).mapHomologicalComplex c).map a)) := by
  simpa only [] using quasiIso_iff_evaluation ((P.mapHomologicalComplex c).map a)

end HomologicalComplex
