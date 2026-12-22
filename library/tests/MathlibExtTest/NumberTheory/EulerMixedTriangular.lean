/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EulerMixedTriangular
import Mathlib.Tactic

-- Three requires a positive triangular term: it is not a sum of two squares.
example : ∃ x y z : ℕ, 0 < z ∧ 3 = x ^ 2 + y ^ 2 + Nat.polygonalNumber 3 z := by
  obtain ⟨x, y, z, h⟩ := Nat.exists_two_squares_add_triangular 3
  refine ⟨x, y, z, ?_, h⟩
  by_contra! hz
  rw [show z = 0 by omega] at h
  norm_num [Nat.polygonalNumber_eq] at h
  have hx : x ≤ 1 := by nlinarith
  have hy : y ≤ 1 := by nlinarith
  interval_cases x <;> interval_cases y <;> norm_num at h
