/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.Condensed.CompletedIntegralCompactModel

/-! # Realization and coverage of the completed integral compact model -/

open CategoryTheory
open MathlibExt.Condensed.SolidAnalyticModules MathlibExt.Condensed.AdicSolidGenerators
open MathlibExt.Condensed.GeometricDGModules MathlibExt.Condensed.PerfectoidSolidCoefficientModels
open MathlibExt.RingTheory.CompleteHuberPairModels
open WantedExt.AlgebraicGeometry.SolidAlmostCoefficients

attribute [local instance] HasDerivedCategory.standard

namespace MathlibExtTest.Condensed.CompletedIntegralCompactModel

variable (A : Type 1) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (G : Profinite.{0} → GeometricDerived A)

-- The map is an identity on complexes, not just an isomorphism on homology.
example (i j : (CompactDGModel.ofGenerators A G).objects) :
    (CompactDGModel.ofGenerators A G).realization.map i j = 𝟙 _ := rfl

example (K : GeometricDerived A) :
    let M := CompactDGModel.ofGenerators A G
    FiniteHull A G K ↔
      ∃ i : M.objects, Nonempty (DerivedCategory.Q.obj (M.realization.obj i).obj ≅ K) := by
  intro M
  refine ⟨M.covers K, ?_⟩
  rintro ⟨i, ⟨e⟩⟩ P gen zero shift cone retract
  exact retract K _ e.inv e.hom e.inv_hom_id (M.image i P gen zero shift cone retract)

-- Test the actual composite of free module, analytic reflection and completion, in every shift.
example (p : ℕ) [Fact p.Prime] (P : PerfectoidPair p) [Nontrivial P.ring]
    (E : RestrictionInput (IntegralRing p P) ⊤)
    (L : AnalyticReflection (IntegralRing p P) ⊤ E)
    (I : Ideal (IntegralRing p P)) (hAdic : IsAdic I)
    [IsAdicComplete I (IntegralRing p P)] (hFinite : I.FG)
    (C : CompletionModel (IntegralRing p P) I)
    (ha : IsAnalyticComplete (IntegralRing p P) ⊤ E (unitObject (IntegralRing p P)))
    (hc : IsComplete (IntegralRing p P) I (unitObject (IntegralRing p P)))
    (S : Profinite.{0}) (n : ℤ) :
    let M := completedIntegralCompactModel p P E L I hAdic hFinite C ha hc
    ∃ i : M.objects, Nonempty (DerivedCategory.Q.obj (M.realization.obj i).obj ≅
      (C.functor.obj (L.functor.obj (freeProfiniteObject (IntegralRing p P) S)))⟦n⟧) := by
  intro M
  exact M.covers _ fun _ gen _ shift _ _ ↦ shift _ n (gen S)

end MathlibExtTest.Condensed.CompletedIntegralCompactModel
