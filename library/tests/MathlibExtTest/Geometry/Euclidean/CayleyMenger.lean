/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.CayleyMenger
import Mathlib.Tactic.NormNum

/-! Tests for the Euclidean metric, the sign in dimension one, and repeated vertices. -/

open SimplexCM

/-- The squared length of a diagonal edge uses both coordinates, not just the larger one. -/
example : distSq (n := 2) ![![0, 0], ![3, 4], ![0, 4]] 0 1 = 25 := by
  norm_num [distSq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- A segment of length three has positive Cayley–Menger determinant eighteen. -/
example : cm (n := 1) ![![2], ![5]] = 18 := by
  rw [cm_eq, Matrix.det_fin_one]
  norm_num [polar, polarBlock, distSq, EuclideanSpace.real_norm_sq_eq]

/-- Repeating the same vertex gives zero, without imposing independence on the input. -/
example (q : Fin 2 → ℝ) : cm (n := 2) (fun _ ↦ q) = 0 := by
  apply ((formula (n := 2) (by decide) _).2.1).mpr
  intro h
  exact (by decide : (0 : Fin 3) ≠ 1) (h.injective rfl)
