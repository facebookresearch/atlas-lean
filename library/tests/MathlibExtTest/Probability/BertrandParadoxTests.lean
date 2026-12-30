/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BertrandParadox
import Mathlib.Tactic.NormNum

/-!
# Tests for Bertrand's paradox

* The chord between the points at the positions $1/3$ and $0$ has the length $\sqrt3$.
* The chord at the distance $1/2$ from the centre has the length $\sqrt3$, and the diameter has the
  length $2$.
* The three probabilities $1/4 < 1/3 < 1/2$ are different.

The examples have no hypothesis.
-/

namespace MathlibExtTest.Probability.BertrandParadox

open MeasureTheory ProbabilityTheory Real MathlibExt.Probability.BertrandParadox AddCircle

/-- The chord between the points at the positions $1/3$ and $0$ has the length $\sqrt3$. -/
example : chordBetween ((1 / 3 : ℝ) : UnitAddCircle) 0 = √3 := by
  have h : (equivIco 1 0 (((1 / 3 : ℝ) : UnitAddCircle) - 0) : ℝ) = 1 / 3 := by
    rw [sub_zero, equivIco_coe_of_mem]
    constructor <;> norm_num
  rw [chordBetween, h, show π * (1 / 3) = π / 3 by ring, sin_pi_div_three]
  ring

/-- The chord at the distance $1/2$ from the centre has the length $\sqrt3$, and the diameter has
the length $2$. -/
example : chordAtDistance (1 / 2) = √3 ∧ chordAtDistance 0 = 2 := by
  constructor
  · rw [chordAtDistance, show (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div' _
      (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  · simp [chordAtDistance]

/-- The three probabilities $1/4 < 1/3 < 1/2$ are different. -/
example :
    (volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1]).real {m | √3 < chordAtDistance ‖m‖} <
      (volume : Measure (UnitAddCircle × UnitAddCircle)).real
        {p | √3 < chordBetween p.1 p.2} ∧
    (volume : Measure (UnitAddCircle × UnitAddCircle)).real {p | √3 < chordBetween p.1 p.2} <
      (volume[|Set.Icc (0 : ℝ) 1]).real {d | √3 < chordAtDistance d} := by
  rw [measureReal_chordAtMidpoint.1, measureReal_chordBetween.1, measureReal_chordAtDistance.1]
  constructor <;> norm_num

end MathlibExtTest.Probability.BertrandParadox
