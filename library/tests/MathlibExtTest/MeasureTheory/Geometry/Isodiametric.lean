/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Geometry.Isodiametric
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Tests for the isodiametric inequality
-/

open MeasureTheory Metric Real
open scoped ENNReal

-- A plane set whose points are pairwise at distance at most `2` has area at most `π`.
example (s : Set (EuclideanSpace ℝ (Fin 2))) (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2) :
    volume s ≤ ENNReal.ofReal π := by
  have h := MathlibExt.EuclideanSpace.volume_le_of_dist_le s hs
  simpa using h

-- On the line, the inequality says that the outer length of a set is at most its diameter.
example (s : Set (EuclideanSpace ℝ (Fin 1))) : volume s ≤ ediam s := by
  have h := MathlibExt.EuclideanSpace.isodiametric_inequality s
  have hball : volume (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
    rw [InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp)]
    simp
  rwa [hball, pow_one, pow_one, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top, one_mul] at h

-- The inner product space form applies to the complex plane: area is at most `π / 4 · diam²`.
example (s : Set ℂ) : volume s ≤ ENNReal.ofReal π / 4 * ediam s ^ 2 := by
  have h := MathlibExt.InnerProductSpace.isodiametric_inequality s
  rw [Complex.finrank_real_complex, Complex.volume_ball] at h
  convert h using 2
  rw [ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  norm_num

-- In dimension `0` the space is a single point of volume `1`, and the bound reads `volume s ≤ 1`.
example (s : Set (EuclideanSpace ℝ (Fin 0))) : volume s ≤ 1 := by
  have h := MathlibExt.EuclideanSpace.isodiametric_inequality s
  have hball : ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ := by
    ext p
    simp [Subsingleton.elim p 0]
  have hvol := (EuclideanSpace.basisFun (Fin 0) ℝ).volume_parallelepiped
  have hpar : parallelepiped ℝ (EuclideanSpace.basisFun (Fin 0) ℝ) = Set.univ := by
    ext p
    simp [parallelepiped, Subsingleton.elim p 0]
  rw [hpar] at hvol
  rwa [hball, hvol, pow_zero, pow_zero, div_one, mul_one] at h

-- A negative distance bound forces the set to be empty, so no sign condition on `D` is needed.
example (s : Set (EuclideanSpace ℝ (Fin 3))) (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ -1) :
    volume s ≤ ENNReal.ofReal ((-1 / 2) ^ 3) * volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  MathlibExt.EuclideanSpace.volume_le_of_dist_le s hs
