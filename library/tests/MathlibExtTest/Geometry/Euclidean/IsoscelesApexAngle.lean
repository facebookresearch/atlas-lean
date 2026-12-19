/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.IsoscelesApexAngle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-! # Tests for the apex angle of an isosceles triangle -/

open Real EuclideanGeometry

-- The statement, with its exact type.
example {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] {b d : ℝ} (hd : 0 < d) {A B S : P} (hAB : dist A B = 2 * b)
    (hS : dist S A = dist S B) (hSM : dist S (midpoint ℝ A B) = d) :
    ∠ A S B = 2 * arctan (b / d) :=
  angle_eq_two_mul_arctan_of_dist_eq hd hAB hS hSM

/-- A point at height `1` above the midpoint of a segment of length `2` in the plane sees it under
a right angle. -/
example : ∠ (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 1] !₂[1, 0] = π / 2 := by
  have hm : midpoint ℝ (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] = !₂[0, 0] := by
    ext i
    fin_cases i <;> simp [midpoint_eq_smul_add]
  rw [angle_eq_two_mul_arctan_of_dist_eq (b := 1) (d := 1) one_pos
    (by rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two]; norm_num [Real.dist_eq])
    (by rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two])
    (by rw [hm, EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two]), div_one, arctan_one]
  ring

/-- The case `b = 0`: when `A = B`, the formula gives the angle `0`. -/
example : ∠ (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 1] !₂[0, 0] = 0 := by
  rw [angle_eq_two_mul_arctan_of_dist_eq (b := 0) (d := 1) one_pos (by simp) rfl
    (by rw [midpoint_self, EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two])]
  simp
