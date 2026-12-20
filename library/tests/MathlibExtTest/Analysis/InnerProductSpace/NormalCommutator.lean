/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.NormalCommutator

/-!
# Tests for commutators with a normal operator
-/

@[expose] public section

open Matrix

namespace MathlibExtTest.Analysis.InnerProductSpace.NormalCommutator

-- Self-adjoint matrices are normal.
example {n : Type*} [Fintype n] {A X : Matrix n n ℂ} (hA : IsSelfAdjoint A)
    (h : Commute A (A * X - X * A)) : Commute A X :=
  have := hA.isStarNormal
  Matrix.commute_of_commute_mul_sub_mul h

-- The rotation by a quarter turn in the plane is skew-symmetric, hence normal.
example (X : Matrix (Fin 2) (Fin 2) ℝ)
    (h : Commute !![0, -1; 1, 0] (!![0, -1; 1, 0] * X - X * !![0, -1; 1, 0])) :
    Commute !![0, -1; 1, 0] X := by
  have hskew : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ∈ skewAdjoint _ := by
    rw [skewAdjoint.mem_iff, star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have := skewAdjoint.isStarNormal_of_mem hskew
  exact Matrix.commute_of_commute_mul_sub_mul h

-- Normality cannot be dropped: a nilpotent Jordan block `N` and `X = diag 0 1` give
-- `N * X - X * N = N`, which commutes with `N`, but `N` does not commute with `X`.
example :
    let N : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    Commute N (N * X - X * N) ∧ ¬ Commute N X := by
  intro N X
  have hNX : N * X - X * N = N := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, X]
  refine ⟨by rw [hNX], fun h ↦ ?_⟩
  have h01 := congrFun (congrFun h.eq 0) 1
  simp [N, X] at h01

-- Skew-adjoint linear endomorphisms of a finite-dimensional inner product space.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a x : E →ₗ[ℝ] E} (ha : ∀ u v, inner ℝ (a u) v = -inner ℝ u (a v))
    (h : Commute a (a * x - x * a)) : Commute a x :=
  LinearMap.commute_of_commute_mul_sub_mul_of_inner_map_eq_neg ha h

-- The trace pairing identity, on `2 × 2` complex matrices.
example (A X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    trace ((A * X - X * A)ᴴ * Y) = trace (Xᴴ * (Aᴴ * Y - Y * Aᴴ)) :=
  Matrix.trace_conjTranspose_mul_sub_mul_mul A X Y

-- A normal map that need not be skew-adjoint, on a complex inner product space: a unitary map.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {u x : E →ₗ[ℂ] E} (hu : u ∈ unitary (E →ₗ[ℂ] E)) (h : Commute u (u * x - x * u)) :
    Commute u x :=
  have := isStarNormal_of_mem_unitary hu
  LinearMap.commute_of_commute_mul_sub_mul h

-- The inner-product characterisation of skew-adjoint maps.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : E →ₗ[ℝ] E} (ha : ∀ u v, inner ℝ (a u) v = -inner ℝ u (a v)) : star a = -a :=
  skewAdjoint.mem_iff.1 (LinearMap.mem_skewAdjoint_iff_inner_map_eq_neg.2 ha)

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (u v : E) : inner ℝ ((0 : E →ₗ[ℝ] E) u) v = -inner ℝ u ((0 : E →ₗ[ℝ] E) v) :=
  LinearMap.mem_skewAdjoint_iff_inner_map_eq_neg.1 (skewAdjoint _).zero_mem u v

end MathlibExtTest.Analysis.InnerProductSpace.NormalCommutator
