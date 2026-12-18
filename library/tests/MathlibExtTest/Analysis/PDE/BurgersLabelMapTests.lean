/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.BurgersLabelMap

/-!
# Tests for the initial-label map of the inviscid Burgers equation

At time zero the map is the identity. A constant velocity translates every label, and the velocity
`g a = a` dilates the line. For the decreasing velocity `g a = -a`, all characteristics meet at
time `1`, where the map sends every label to `0`. The labelled line starts at the initial point
and has the expected time and space coordinates.
-/

open MathlibExt.Analysis.ScalarConservationLawWanted
open MathlibExt.Analysis.InnerProductSpace.LineIsometry (lineIsometry)

namespace MathlibExtTest.Analysis.PDE.BurgersLabelMap

-- At time zero every label stays where it is.
example (g : ℝ → ℝ) (a : ℝ) : burgersLabelMap g 0 a = a := by
  simp [burgersLabelMap]

-- A constant velocity `c` moves every label by `c * t`.
example (c t a : ℝ) : burgersLabelMap (fun _ => c) t a = a + c * t := by
  simp [burgersLabelMap, mul_comm]

-- The velocity `g a = a` dilates the line by the factor `1 + t`.
example (t a : ℝ) : burgersLabelMap id t a = (1 + t) * a := by
  simp [burgersLabelMap]
  ring

-- For the decreasing velocity `g a = -a`, all labels reach `0` at time `1`: the characteristics
-- cross there.
example (a : ℝ) : burgersLabelMap (fun x => -x) 1 a = 0 := by
  simp [burgersLabelMap]

-- At time zero the labelled line passes through the initial point, with time coordinate `0`
-- and space coordinate `a`.
example (g : ℝ → ℝ) (a : ℝ) :
    burgersLabelLine g a 0 = MathlibExt.Analysis.ScalarConservationLawWanted.spacetimePoint
      (lineIsometry a) 0 := by
  simp [burgersLabelLine, burgersLabelMap]

-- The coordinates of the labelled line at time `t`.
example (g : ℝ → ℝ) (a t : ℝ) :
    burgersLabelLine g a t 0 = t ∧ burgersLabelLine g a t 1 = a + t * g a :=
  ⟨burgersLabelLine_time g a t, burgersLabelLine_space g a t⟩

end MathlibExtTest.Analysis.PDE.BurgersLabelMap
