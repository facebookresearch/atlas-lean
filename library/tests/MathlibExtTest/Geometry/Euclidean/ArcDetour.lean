/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.ArcDetour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for arc and chord detours -/

open ArcDetour Real

/-- Clockwise travel through three quarters of a turn does not use the shorter quarter. -/
example : ArcDetour.length 2 1 (-1) 0 (3 * π / 2) = 3 * π / 2 := by
  rw [length_eq _ _ _ _ _ (by norm_num) (by linarith [pi_pos]), sub_zero]

/-- A semicircle ends a diameter away from its start. -/
example : dist (arc 2 1 1 π) (arc 2 1 1 0) = 2 := by
  rw [chord _ _ _ _ (by norm_num) pi_pos (by linarith [pi_pos]), sin_pi_div_two, mul_one]

/-- The midpoint of a clockwise major arc has a strictly shorter route back along the arc. -/
example : ArcDetour.length 2 1 (-1) 0 (3 * π / 4) <
    ArcDetour.length 2 1 (-1) (3 * π / 4) (3 * π / 2) +
      dist (arc 2 1 (-1) (3 * π / 2)) (arc 2 1 (-1) 0) := by
  have hs : 0 < sin (3 * π / 2 / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  exact detour _ _ _ _ _ (by norm_num) (by linarith [pi_pos]) (by linarith [pi_pos])
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by linarith)

/-- The initial point is allowed as the splitting point. -/
example : ArcDetour.length 0 0 1 0 0 <
    ArcDetour.length 0 0 1 0 π + dist (arc 0 0 1 π) (arc 0 0 1 0) := by
  apply detour _ _ _ _ _ (by norm_num) pi_pos (by linarith [pi_pos]) ⟨le_rfl, pi_pos.le⟩
  rw [sin_pi_div_two]
  linarith [pi_pos]
