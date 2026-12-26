/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.Geometry.CircleSquaring.TorusArea

/-! # Areas of the two scaled figures -/

open MeasureTheory Real MathlibExt.Geometry.CircleSquaring

example : volume.real (disc (1 / 8)) = mass := by
  rw [area_disc (by norm_num) (by norm_num), mass]
  ring

example : volume.real (square (√π / 16)) = mass := by
  have hu : √π < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith [pi_lt_four])
  rw [area_square (by positivity) (by linarith), mass]
  linarith [Real.sq_sqrt Real.pi_pos.le]

example : Sandwich (disc (1 / 8)) ∧ Sandwich (square (√π / 16)) :=
  ⟨disc_sandwich, square_sandwich⟩
