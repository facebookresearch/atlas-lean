/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.CircleSquaring.Boundary

/-! # Boundary estimates with coincident generators -/

open MathlibExt.Geometry.CircleSquaring

example (U : Finset Torus) : boundary 0 U = 0 := by
  simp [boundary, exits]

example (U : Finset Torus) (f : Torus → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (∑ x ∈ U, avg 3 0 f x) = ∑ x ∈ U, f x := by
  have hz : boundary 0 U = 0 := by simp [boundary, exits]
  have h := avg_move (L := 3) (by decide) 0 U hf
  rwa [hz, mul_zero, abs_nonpos_iff, sub_eq_zero] at h
