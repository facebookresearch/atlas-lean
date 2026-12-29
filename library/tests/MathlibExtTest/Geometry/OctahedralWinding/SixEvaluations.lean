/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.SixEvaluations
import Mathlib.Tactic

open Matrix renaming vecCons → put
open Fin renaming tail → rest
open MathlibExt.Geometry.OctahedralWinding
open Set Filter Topology

open scoped ContDiff

example (r : ℝ) (x v : Coord 3) :
    pairMean (fun y => y 0) (put r x) v = x 0 := by
  simp [pairMean]

example (φ : Coord 3 → ℝ) (x : Coord 3) (s t : ℝ) :
    balance φ (frame 0 s) (put 0 x) = balance φ (frame 1 t) (put 0 x) := by
  rw [balance_zero _ (frame_orthogonal _ _), balance_zero _ (frame_orthogonal _ _)]

example (φ : Coord 3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (z : Coord 4)
    (hb : balance φ (frame 0 1) z = 0) (hd : disparity φ (frame 0 1) z = 0) :
    φ (rest z + z 0 • frame 0 0 0) = 0 := by
  obtain ⟨h, h'⟩ := samples_shift φ 0 z
  rw [zero_add, hb] at h
  rw [zero_add, hd, mul_zero] at h'
  exact (zeros_of_samples hφ (frame_orthogonal _ _) z h.symm h'.symm 0).1
