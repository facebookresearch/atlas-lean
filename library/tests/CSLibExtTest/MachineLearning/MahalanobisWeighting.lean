/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.MahalanobisWeighting
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.NormNum

/-! # Normalization and loss of separation for Mahalanobis weightings -/

namespace PairwiseMetric.WeightedDistanceTest

open Matrix WeightedDistance
open scoped Matrix.Norms.L2Operator

example : ¬ IsWeighting (0 : Matrix (Fin 0) (Fin 0) ℝ) := fun h => (lt_irrefl 0) h.1

example : ¬ IsWeighting (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp [IsWeighting, LinearMap.singularValues_zero]

private noncomputable def projection : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal (Pi.single 0 1)

private theorem projection_normalized : IsWeighting projection := by
  rw [isWeighting_iff_opNorm]
  refine ⟨by decide, ?_⟩
  change ‖projection‖ = 1
  rw [projection, Matrix.l2_opNorm_diagonal, Pi.norm_single, norm_one]

example : IsGreatest (Set.range projection.toEuclideanLin.singularValues) 1 :=
  (isWeighting_iff_greatest _).mp projection_normalized |>.2

example : rho projection ![0, 1] ![0, 0] = 0 := by
  rw [rho_eq_zero_iff]
  funext i
  simp [projection, Matrix.mulVec_diagonal, Pi.single_apply]
  split <;> simp_all

example : ∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsWeighting A ∧ ∃ x y, x ≠ y ∧ rho A x y = 0 := by
  obtain ⟨A, hA, hd⟩ := exists_singular_weighting
  exact ⟨A, hA, (exists_distinct_iff_det_eq_zero A).mpr hd⟩

-- This nonsymmetric matrix distinguishes the two possible orders of the factors.
example : rho !![1, 2; 0, 1] ![0, 1] ![0, 0] = 5 := by
  rw [gram _ (⟨![0, 1], ![0, 0], false⟩ : Pair 2)]
  norm_num [Pair.score, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]

end PairwiseMetric.WeightedDistanceTest
