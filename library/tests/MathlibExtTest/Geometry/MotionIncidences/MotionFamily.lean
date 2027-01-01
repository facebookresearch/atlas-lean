/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.MotionFamily

/-! # Exchanging the two endpoints of a nonzero segment -/

namespace MathlibExt.Geometry.MotionIncidences

local notation "P" => EuclideanSpace ℝ (Fin 2)

example (p q : P) (h : p ≠ q) : Cross (motion p q) (motion q p) := by
  apply cross_of_dist (dist_comm _ _)
  intro he
  apply h
  have hz : (2 : ℝ) • (p - q) = 0 := by rw [two_smul]; nth_rw 1 [he]; abel
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by norm_num))

example (p : P) : (motions {p}).card = 1 := by simp [card_motions]

end MathlibExt.Geometry.MotionIncidences
