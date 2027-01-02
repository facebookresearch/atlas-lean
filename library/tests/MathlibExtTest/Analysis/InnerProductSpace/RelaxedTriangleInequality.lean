/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.RelaxedTriangleInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for the relaxed triangle inequality for the squared Euclidean norm

The side each weight is on, the equality case `v = a • u`, and the inequality in coordinates.
-/

-- The weight `1 + a` is on the first vector and `1 + a⁻¹` on the second.
example (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖u + v‖ ^ 2 ≤ 3 / 2 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 := by
  have h := EuclideanSpace.norm_add_sq_le_one_add_mul_add_one_add_inv_mul
    (a := 1 / 2) (by norm_num) u v
  norm_num at h
  exact h

-- Equality holds at `v = a • u`, so for `u ≠ 0` neither weight can be lowered alone.
example {d : ℕ} {a : ℝ} (ha : 0 < a) (u : EuclideanSpace ℝ (Fin d)) :
    ‖u + a • u‖ ^ 2 = (1 + a) * ‖u‖ ^ 2 + (1 + a⁻¹) * ‖a • u‖ ^ 2 := by
  have h : ‖u + a • u‖ = (1 + a) * ‖u‖ := by
    rw [show u + a • u = (1 + a) • u by rw [add_smul, one_smul], norm_smul,
      Real.norm_of_nonneg (by positivity)]
  rw [h, norm_smul, Real.norm_of_nonneg ha.le]
  field_simp
  ring

-- The norm is the Euclidean one: the inequality in coordinates.
example {d : ℕ} {a : ℝ} (ha : 0 < a) (u v : EuclideanSpace ℝ (Fin d)) :
    ∑ i, (u i + v i) ^ 2 ≤ (1 + a) * ∑ i, u i ^ 2 + (1 + a⁻¹) * ∑ i, v i ^ 2 := by
  simpa [EuclideanSpace.real_norm_sq_eq] using
    EuclideanSpace.norm_add_sq_le_one_add_mul_add_one_add_inv_mul ha u v
