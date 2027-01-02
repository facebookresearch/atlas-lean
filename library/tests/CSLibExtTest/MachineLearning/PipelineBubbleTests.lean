/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PipelineBubble
import Mathlib.Tactic.NormNum

/-!
# Tests for the idle time of pipeline-parallel training

* With $p = 2$ stages, $m = 2$ micro-batches and passes of one slot, the GPipe forward passes start
  at $0, 1, 1, 2$ and the backward passes at $4, 5, 3, 4$; the step takes $6$ slots.
* With $p = m = 8$ and passes of one slot, every schedule takes at least $30$ slots and leaves at
  least the share $7/15$ of the stage-slots it holds idle; GPipe leaves exactly $7/15$.
* With $p = 8$ stages and $m = 63$ micro-batches, the idle share of GPipe is $1/10$.

The two examples on every schedule assume that the start times form a pipeline schedule for
$p = m = 8$ and passes of one slot; the other examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.PipelineBubble

open Cslib.MachineLearning.PipelineBubble

/-- The GPipe start times for $p = m = 2$ and passes of one slot. -/
example : (gpipeForward 1 0 0, gpipeForward 1 0 1, gpipeForward 1 1 0, gpipeForward 1 1 1) =
      (0, 1, 1, 2) ∧
    (gpipeBackward 2 2 1 1 0 0, gpipeBackward 2 2 1 1 0 1, gpipeBackward 2 2 1 1 1 0,
      gpipeBackward 2 2 1 1 1 1) = (4, 5, 3, 4) := by
  decide

/-- With $p = m = 2$ and passes of one slot, the GPipe step takes $6$ slots. -/
example : stepTime 2 2 1 1 (gpipeForward 1) (gpipeBackward 2 2 1 1) = 6 :=
  stepTime_gpipe 1 1 (by norm_num) (by norm_num)

/-- With $p = m = 8$ and passes of one slot, every schedule takes at least $30$ slots. -/
example (tf tb : ℕ → ℕ → ℕ) (h : IsPipelineSchedule 8 8 1 1 tf tb) :
    30 ≤ stepTime 8 8 1 1 tf tb :=
  le_stepTime (by norm_num) (by norm_num) h

/-- With $p = m = 8$ and passes of one slot, every schedule leaves at least the share $7/15$ of the
stage-slots it holds idle. -/
example (tf tb : ℕ → ℕ → ℕ) (h : IsPipelineSchedule 8 8 1 1 tf tb) :
    7 / 15 ≤
      ((8 : ℝ) * stepTime 8 8 1 1 tf tb - 8 * 8 * (1 + 1)) / (8 * stepTime 8 8 1 1 tf tb) := by
  have h' := (idleShare_le (by norm_num) (by norm_num) (by norm_num) h).1
  norm_num at h' ⊢
  exact h'

/-- With $p = m = 8$ and passes of one slot, GPipe leaves the share $7/15$ of the stage-slots it
holds idle. -/
example : ((8 : ℝ) * stepTime 8 8 1 1 (gpipeForward 1) (gpipeBackward 8 8 1 1) -
      8 * 8 * (1 + 1)) / (8 * stepTime 8 8 1 1 (gpipeForward 1) (gpipeBackward 8 8 1 1)) =
      7 / 15 := by
  have h := (idleShare_le (p := 8) (m := 8) (f := 1) (g := 1) (by norm_num) (by norm_num)
    (by norm_num) (isPipelineSchedule_gpipe 8 1 1 (by norm_num))).2
  norm_num at h
  norm_num
  exact h.symm

/-- With $p = 8$ stages and $m = 63$ micro-batches of passes of one slot, GPipe leaves the share
$1/10$ of the stage-slots it holds idle. -/
example : ((8 : ℝ) * stepTime 8 63 1 1 (gpipeForward 1) (gpipeBackward 8 63 1 1) -
      8 * 63 * (1 + 1)) / (8 * stepTime 8 63 1 1 (gpipeForward 1) (gpipeBackward 8 63 1 1)) =
      1 / 10 := by
  rw [stepTime_gpipe 1 1 (by norm_num) (by norm_num)]
  norm_num

end CSLibExtTest.MachineLearning.PipelineBubble
