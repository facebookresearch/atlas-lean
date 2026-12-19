/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.SimplexVolumeDeterminant
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MeasureTheory

namespace MathlibExtTest.SimplexVolumeDeterminant

private def translatedTriangle : Fin 3 → Fin 2 → ℝ := ![![1, 1], ![1, 4], ![5, 1]]

private theorem translatedTriangle_edges :
    (Matrix.of fun i j : Fin 2 => translatedTriangle j.succ i - translatedTriangle 0 i) =
      !![0, 4; 3, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [translatedTriangle, Matrix.of_apply]

/-- A translated right triangle with the two edge columns in negative orientation has area six. -/
example : volume (convexHull ℝ (Set.range translatedTriangle)) = 6 := by
  rw [volume_convexHull_fin_succ_eq_det (n := 2) (by decide), translatedTriangle_edges]
  norm_num [Matrix.det_fin_two]
  apply (ENNReal.mul_left_inj (c := 2) (by norm_num) (by simp)).mp
  rw [ENNReal.div_mul_cancel (by norm_num) (by simp)]
  norm_num

private def collapsedTriangle : Fin 3 → Fin 2 → ℝ := ![![1, 1], ![3, 5], ![2, 3]]

private theorem collapsedTriangle_edges :
    (Matrix.of fun i j : Fin 2 => collapsedTriangle j.succ i - collapsedTriangle 0 i) =
      !![2, 1; 4, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [collapsedTriangle, Matrix.of_apply]

/-- Three distinct collinear points have area zero and form an affinely dependent family. -/
example : volume (convexHull ℝ (Set.range collapsedTriangle)) = 0 ∧
    ¬ AffineIndependent ℝ collapsedTriangle := by
  have hz : volume (convexHull ℝ (Set.range collapsedTriangle)) = 0 := by
    rw [volume_convexHull_fin_succ_eq_det (n := 2) (by decide), collapsedTriangle_edges]
    norm_num [Matrix.det_fin_two]
  exact ⟨hz, (volume_convexHull_fin_succ_eq_zero_iff (n := 2) (by decide) _).mp hz⟩

/-- The determinant side of the bundled statement also detects the collinear triple. -/
example : ¬ AffineIndependent ℝ collapsedTriangle := by
  have h := volume_convexHull_fin_succ_eq_det_and_eq_zero_iff (n := 2) (by decide)
    collapsedTriangle
  rw [collapsedTriangle_edges] at h
  exact h.2.2.mp (by norm_num [Matrix.det_fin_two])

end MathlibExtTest.SimplexVolumeDeterminant
