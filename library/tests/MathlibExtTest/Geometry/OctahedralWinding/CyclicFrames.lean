/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.CyclicFrames
import Mathlib.Tactic

open MathlibExt.Geometry.OctahedralWinding
open Set Filter Topology

example (s : ℝ) : frame 0 (s + 1) 0 = frame 0 s 2 := frame_shift s 0

example (i j : Fin 3) (h : i ≠ j) : frame 0 0 i ⬝ᵥ frame 0 0 j = 0 := by
  rw [frame_orthogonal 0 0 i j, ite_eq_right h]

example (h : ℝ) : frame h 3 = frame h 0 := frame_period h
