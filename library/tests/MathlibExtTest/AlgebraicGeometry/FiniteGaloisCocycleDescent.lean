/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FiniteGaloisCocycleDescent

open AlgebraicGeometry BrauerEvaluation BrauerCoefficients

variable (K : Type) [Field K]

example (c : TwoCocycles K) :
    ∃ P : GaloisCechChart K, ∀ g h : Field.absoluteGaloisGroup K,
      (inhomogeneousValue K c g h).toMul.val ∈ P.E := by
  obtain ⟨P, u, hu⟩ := finiteCocycleTable K c
  refine ⟨P, fun g h => ?_⟩
  change (((TopRep.homogeneousCochains (unitsRep K)).iCycles 2 c).val 1 g (g * h)).toMul.val ∈ P.E
  rw [← hu]
  exact Subtype.property _

example (c : TwoCocycles K) :
    ∃ P : GaloisCechChart K, ∃ x : P.Eˣ, ∀ g : Field.absoluteGaloisGroup K,
      sepAutomorphism g (P.E.val x.val) =
        (((TopRep.homogeneousCochains (unitsRep K)).iCycles 2 c).val g g g).toMul.val := by
  obtain ⟨P, u, hu⟩ := finiteCocycleTable K c
  refine ⟨P, u ((sepAutomorphism (K := K) 1).restrictNormal P.E)
    ((sepAutomorphism (K := K) 1).restrictNormal P.E), fun g => ?_⟩
  simpa only [inv_mul_cancel] using hu g g g
