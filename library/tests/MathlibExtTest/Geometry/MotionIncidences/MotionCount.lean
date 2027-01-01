/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.MotionCount

/-! # Equal-distance quadruples on the empty set and a singleton -/

namespace MathlibExt.Geometry.MotionIncidences

local notation "P" => EuclideanSpace ℝ (Fin 2)

example : quadruples (∅ : Finset P) = ∅ := by simp [quadruples, pairs]

example (p : P) : (quadruples {p}).card ≤ 1 + (edges (motions {p})).card := by
  simpa using quadruples_le {p}

end MathlibExt.Geometry.MotionIncidences
