/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.BallWaveModes
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Metric Set
open scoped Laplacian
open MathlibExt.Analysis.Fourier.HalfSpaceLaplaceDecayEstimateWanted (R3)
open MathlibExt.Analysis.SpecialFunctions.BallWaveModes

-- Along the standard basis, the Laplacian is the sum of the three second derivatives
-- $v_{x_1x_1} + v_{x_2x_2} + v_{x_3x_3}$.
example (v : R3 → ℝ) (x : R3) :
    Δ v x = ∑ i : Fin 3,
      fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [iteratedFDeriv_two_apply]

-- The constant wave is a classical product mode in the unit ball with unit speed.
example : IsBallProductMode 1 1 (fun _ => 1) (fun _ => 1) where
  radius_pos := one_pos
  speed_pos := one_pos
  contDiff_time := contDiff_const
  contDiffOn_space := contDiffOn_const
  wave t x _ := by simp [InnerProductSpace.laplacian_const]
  ne_zero := ⟨0, 0, by simp, by norm_num⟩

-- The constant wave satisfies the Neumann wall condition and not the Dirichlet one.
example : NeumannWall 1 (fun _ _ => 1) := fun _ _ _ => hasDerivWithinAt_const _ _ _

example : ¬ DirichletWall 1 (fun _ _ => 1) := by
  intro h
  have hx : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ sphere (0 : R3) 1 := by simp
  exact one_ne_zero (h 0 _ hx)

-- The zero wave satisfies both wall conditions; it is excluded from product modes by `ne_zero`.
example : DirichletWall 1 (fun _ _ => 0) ∧ NeumannWall 1 (fun _ _ => 0) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => hasDerivWithinAt_const _ _ _⟩

example (a c : ℝ) : ¬ IsBallProductMode a c (fun _ => 0) (fun _ => 0) :=
  fun h => by simpa using h.ne_zero
