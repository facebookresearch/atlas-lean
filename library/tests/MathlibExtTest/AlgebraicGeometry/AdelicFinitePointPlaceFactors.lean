/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AdelicFinitePointPlaceFactors
import MathlibExt.AlgebraicGeometry.FiniteAdelicTensorFactorsCompletedPlaceNorm
import MathlibExt.AlgebraicGeometry.FiniteAdelicTensorFactorsTotalLocalDegree
import Batteries.Tactic.Lint

/-! Tests of the local degrees and field norms for the constructed adelic factors. -/

open MathlibExt.AlgebraicGeometry
open PlacewiseMetrizedLineModels AdelicFinitePointNormModels FiniteAdelicTensorFactors
open WantedExt.AlgebraicGeometry.AdelicFinitePointNormModels
open WantedExt.AlgebraicGeometry.FiniteAdelicTensorFactors

attribute [local instance] normPlaceAlgebra

-- Lengths are counted, even when the tensor algebra is not reduced.
example (K E : Type) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    (A : AdelicField K) (v : A.places) :
    let D := placeFactors K E A
    ∑ i : (D.factorization v).index, completionWeight (D.factorization v) (D.completions v) i =
      Module.finrank K E := by
  let D := placeFactors K E A
  refine Eq.trans ?_ (totalLocalDegree K E (A.completion v) (D.factorization v))
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (factorLength (D.factorization v) i * ·)
    ((D.completions v).comparison i).toLinearEquiv.finrank_eq.symm

-- The norm from the constructed local fields recovers the original determinant norm.
example (K E : Type) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    (A : AdelicField K) (v : A.places) (a : E) :
    let D := placeFactors K E A
    completedNorm (D.factorization v) (D.completions v) a = ‖A.embedding v (Algebra.norm K a)‖ :=
  (completedPlaceNorm K E (A.completion v) _ _ a).symm

#print axioms WantedExt.AlgebraicGeometry.AdelicFinitePointNormModels.placeFactors
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.AdelicFinitePointPlaceFactors
