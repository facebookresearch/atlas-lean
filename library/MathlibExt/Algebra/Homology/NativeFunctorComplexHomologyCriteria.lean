/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexCoefficientCoherence
public import MathlibExt.Algebra.Homology.PointwiseMappedCoefficientCriteria

/-!
# Actual original family criteria for assembled homology

Native pointwise homology comparison reads the original components of
an assembled natural transformation. It detects zero, mono, epi and
invertible homology maps in each degree. The native quasi-isomorphism
criterion is reused directly. After an additive coefficient, the same
criteria concern actual mapped complexes, without an exactness premise
or an identification with images of original homology.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uE vE uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} {c : ComplexShape ι}
  {F G : J ⥤ HomologicalComplex D c}

/-- Actual original natural components detect zero of assembled homology in any complex degree. -/
theorem ofFunctorMap_homologyMap_zero_iff (a : F ⟶ G) (i : ι) :
    homologyMap (ofFunctorMap a) i = 0 ↔ ∀ j : J, homologyMap (a.app j) i = 0 := by
  simpa only [] using homologyMap_eq_zero_iff_evaluations (ofFunctorMap a) i

/-- Actual original natural components detect monicity of assembled homology in every degree. -/
theorem ofFunctorMap_homologyMap_mono_iff (a : F ⟶ G) (i : ι) :
    Mono (homologyMap (ofFunctorMap a) i) ↔ ∀ j : J, Mono (homologyMap (a.app j) i) := by
  simpa only [] using ShortComplex.mono_homologyMap_iff_evaluations
    ((shortComplexFunctor (J ⥤ D) c i).map (ofFunctorMap a))

/-- Actual original natural components detect epicity of assembled homology in every degree. -/
theorem ofFunctorMap_homologyMap_epi_iff (a : F ⟶ G) (i : ι) :
    Epi (homologyMap (ofFunctorMap a) i) ↔ ∀ j : J, Epi (homologyMap (a.app j) i) := by
  simpa only [] using ShortComplex.epi_homologyMap_iff_evaluations
    ((shortComplexFunctor (J ⥤ D) c i).map (ofFunctorMap a))

/-- Native componentwise quasi-isomorphisms characterize an actual assembled quasi-isomorphism. -/
theorem ofFunctorMap_quasiIso_iff (a : F ⟶ G) :
    QuasiIso (ofFunctorMap a) ↔ ∀ j : J, QuasiIso (a.app j) := by
  simpa only [] using quasiIso_iff_evaluation (ofFunctorMap a)

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  (H : D ⥤ E) [H.Additive]

local notation "R" => (Functor.whiskeringRight J D E).obj H

/-- Original actual mapped natural components detect zero homology after an additive coefficient. -/
theorem map_ofFunctorMap_homologyMap_zero_iff (a : F ⟶ G) (i : ι) :
    homologyMap ((R.mapHomologicalComplex c).map (ofFunctorMap a)) i = 0 ↔
      ∀ j : J, homologyMap ((H.mapHomologicalComplex c).map (a.app j)) i = 0 := by
  simpa only [] using mappedCoefficient_homologyMap_zero_iff H (ofFunctorMap a) i

/--
Original actual mapped components detect quasi-isomorphism after an arbitrary additive
coefficient.
-/
theorem map_ofFunctorMap_quasiIso_iff (a : F ⟶ G) :
    QuasiIso ((R.mapHomologicalComplex c).map (ofFunctorMap a)) ↔
      ∀ j : J, QuasiIso ((H.mapHomologicalComplex c).map (a.app j)) := by
  simpa only [] using mappedCoefficient_quasiIso_iff_evaluations H (ofFunctorMap a)

end HomologicalComplex
