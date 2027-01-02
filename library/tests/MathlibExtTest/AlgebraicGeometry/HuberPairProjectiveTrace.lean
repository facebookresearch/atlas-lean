/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HuberPairProjectiveTrace

/-!
# Tests for the trace defined by a dual basis

In the standard dual basis of `R × R`, multiplication by `(a, b)` has a diagonal matrix and
trace `a + b`.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.HuberPairProjectiveTrace

open MathlibExt.AlgebraicGeometry.HuberPairProjectiveTrace.Internal

variable (R : Type*) [CommRing R]

/-- The standard dual basis of `R × R`. -/
private def prodDualBasis : DualBasis R (R × R) (Fin 2) where
  vec := ![(1, 0), (0, 1)]
  coord := ![LinearMap.fst R R R, LinearMap.snd R R R]
  sum_coord_smul s := by simp [Fin.sum_univ_two]

example (a b : R) : (prodDualBasis R).trace (a, b) = a + b := by
  simp [DualBasis.trace_apply, prodDualBasis, Fin.sum_univ_two]

example (a b : R) : (prodDualBasis R).matrix (a, b) = !![a, 0; 0, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [DualBasis.matrix, prodDualBasis]

end MathlibExtTest.AlgebraicGeometry.HuberPairProjectiveTrace
