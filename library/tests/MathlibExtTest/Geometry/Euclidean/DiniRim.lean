/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import MathlibExt.Geometry.Euclidean.DiniRim

/-! # Closedness and separation of turns of the Dini rim -/

open DiniRim Real Set

/-- The rim with `a = 1` has closed image. -/
example : IsClosed (range (rim 1)) := (closed_rim 1 zero_lt_one).1

/-- For `a > 0`, the embedding separates angles one turn apart. -/
example {a : ℝ} (ha : 0 < a) : rim a 0 ≠ rim a (2 * π) :=
  fun h ↦ two_pi_pos.ne ((closed_rim a ha).2.isEmbedding.injective h)

/-- At zero pitch the same two parameters give one point. -/
example : rim 0 0 = rim 0 (2 * π) := by simp [rim]
