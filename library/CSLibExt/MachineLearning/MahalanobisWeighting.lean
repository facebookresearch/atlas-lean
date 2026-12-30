/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PairwiseMetricRepresenter
public import Mathlib.Analysis.InnerProductSpace.SingularValues
import MathlibExt.Analysis.InnerProductSpace.NormalSquareSingularValues
import MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Mahalanobis weightings of unit spectral norm

A weighting acts on the difference of two feature vectors. Its Gram matrix
converts the squared Euclidean norm of that image into a pairwise score.
-/

@[expose] public section

set_option autoImplicit false

namespace PairwiseMetric.WeightedDistance

open Matrix
open MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation

variable {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)

/-- **Mahalanobis weightings of unit spectral norm.** A real square matrix is a
weighting when the dimension is positive and the largest singular value of its
Euclidean linear map is exactly one. Singular matrices are allowed.

Source: N. Verma and K. Branson, [*Sample Complexity of Learning Mahalanobis Distance
Metrics*](https://proceedings.neurips.cc/paper_files/paper/2015/file/81c8727c62e800be708dbf37c4695dff-Paper.pdf),
Advances in Neural Information Processing Systems 28 (2015), §2, p. 2, including
footnote 1. (not read; unverified) -/
def IsWeighting : Prop :=
  0 < d ∧ A.toEuclideanLin.singularValues 0 = 1

/-- A weighting has positive dimension and one as the greatest value of the singular
value sequence, and conversely. Index zero is maximal by `LinearMap.singularValues_antitone`. -/
theorem isWeighting_iff_greatest :
    IsWeighting A ↔ 0 < d ∧ IsGreatest (Set.range A.toEuclideanLin.singularValues) 1 := by
  have hmax : IsGreatest (Set.range A.toEuclideanLin.singularValues)
      (A.toEuclideanLin.singularValues 0) := by
    refine ⟨⟨0, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact A.toEuclideanLin.singularValues_antitone (Nat.zero_le i)
  exact and_congr_right fun _ => ⟨fun h => h ▸ hmax, fun h => hmax.unique h⟩

/-- By `opNorm_eq_singularValues_zero`, a weighting is equivalently a real square
matrix in positive dimension with Euclidean operator norm one. -/
theorem isWeighting_iff_opNorm :
    IsWeighting A ↔ 0 < d ∧ ‖A.toEuclideanLin.toContinuousLinearMap‖ = 1 := by
  rw [IsWeighting, opNorm_eq_singularValues_zero]

/-- The squared distance is the squared Euclidean norm of the image of the
displacement. The formula applies to any real square matrix and assumes no metric axioms. -/
noncomputable def rho (x y : Fin d → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (A.mulVec (x - y))‖ ^ 2

/-- For either label, the squared distance between the two vectors of a pair
equals its `Pair.score` with the Gram matrix $A^\top A$. -/
theorem gram (t : Pair d) : rho A t.left t.right = t.score (Aᵀ * A) := by
  rw [rho, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial,
    Pair.score, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _ Aᵀ, Matrix.vecMul_transpose]

/-- The squared distance vanishes exactly when the two vectors have equal images
under the matrix, by `Matrix.mulVec_sub` and definiteness of the Euclidean norm. -/
theorem rho_eq_zero_iff (x y : Fin d → ℝ) :
    rho A x y = 0 ↔ A.mulVec x = A.mulVec y := by
  simp [rho, Matrix.mulVec_sub, sub_eq_zero]

/-- A real square matrix gives squared distance zero to some distinct pair exactly
when it is singular. The kernel criterion is `Matrix.exists_mulVec_eq_zero_iff`. -/
theorem exists_distinct_iff_det_eq_zero :
    (∃ x y, x ≠ y ∧ rho A x y = 0) ↔ A.det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨x, y, hne, hxy⟩
    refine ⟨x - y, sub_ne_zero.mpr hne, ?_⟩
    rw [Matrix.mulVec_sub, (rho_eq_zero_iff A x y).mp hxy, sub_self]
  · rintro ⟨v, hv, hz⟩
    exact ⟨v, 0, hv, (rho_eq_zero_iff A v 0).mpr (hz.trans (A.mulVec_zero).symm)⟩

/-- A singular weighting exists in dimension two. It represents the real plane
operator from `LinearMap.exists_square_zero_singularValues_zero_eq_one`. -/
theorem exists_singular_weighting :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, IsWeighting B ∧ B.det = 0 := by
  obtain ⟨N, hsq, hone, _⟩ := LinearMap.exists_square_zero_singularValues_zero_eq_one
  let B := Matrix.toEuclideanLin.symm N
  have hB : B.toEuclideanLin = N := Matrix.toEuclideanLin.apply_symm_apply N
  refine ⟨B, ⟨by decide, by rw [hB, hone]⟩, ?_⟩
  have hzero : B * B = 0 := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, map_zero, hB]
    rw [pow_two] at hsq
    exact hsq
  have hd := congrArg Matrix.det hzero
  rw [Matrix.det_mul, Matrix.det_zero] at hd
  exact mul_self_eq_zero.mp hd

end PairwiseMetric.WeightedDistance
