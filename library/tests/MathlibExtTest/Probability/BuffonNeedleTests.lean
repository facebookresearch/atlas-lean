/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BuffonNeedle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum

/-!
# Tests for Buffon's needle

* A needle as long as the spacing crosses a line with probability $2/\pi$, between $0.636$ and
  $0.637$.
* A needle of half the spacing crosses a line with probability $1/\pi$.

The examples assume a spacing $d > 0$.
-/

namespace MathlibExtTest.Probability.BuffonNeedle

open MeasureTheory ProbabilityTheory Real Set MathlibExt.Probability.BuffonNeedle

/-- A needle as long as the spacing crosses a line with probability $2/\pi$, between $0.636$ and
$0.637$. -/
example {d : ℝ} (hd : 0 < d) :
    ((volume[|Icc (0 : ℝ) (d / 2)]).prod (volume[|Icc (0 : ℝ) (π / 2)])).real
        {p | p.1 ≤ d / 2 * sin p.2} = 2 / π ∧ 0.636 < 2 / π ∧ 2 / π < 0.637 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(crossing_probability hd le_rfl).1]
    field_simp
  · rw [lt_div_iff₀ pi_pos]
    linarith [pi_lt_d4]
  · rw [div_lt_iff₀ pi_pos]
    linarith [pi_gt_d2]

/-- A needle of half the spacing crosses a line with probability $1/\pi$. -/
example {d : ℝ} (hd : 0 < d) :
    ((volume[|Icc (0 : ℝ) (d / 2)]).prod (volume[|Icc (0 : ℝ) (π / 2)])).real
        {p | p.1 ≤ d / 2 / 2 * sin p.2} = 1 / π := by
  rw [(crossing_probability (by positivity : 0 < d / 2) (by linarith)).1]
  field_simp

end MathlibExtTest.Probability.BuffonNeedle
