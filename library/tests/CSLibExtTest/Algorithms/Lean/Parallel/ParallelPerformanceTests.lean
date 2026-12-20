/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Parallel.ParallelPerformance
import Mathlib.Tactic.NormNum

open Cslib.Algorithms.Lean.Parallel

-- These are synthetic times. All four relevant entries are distinct: T(3, 1) = 12,
-- T(3, 2) = 2, T(6, 1) = 20, and T(6, 2) = 16.
private noncomputable def timings : ParallelTiming where
  elapsed n p := if n = 3 then (if p = 1 then 12 else 2) else (if p = 1 then 20 else 16)
  elapsed_pos := by
    intro n p
    split <;> split <;> norm_num

example : timings.speedup 3 2 = 6 := by
  norm_num [ParallelTiming.speedup, timings]

example : timings.strongEfficiency 3 2 = 3 := by
  norm_num [ParallelTiming.strongEfficiency, ParallelTiming.speedup, timings]

example : timings.weakEfficiency 3 2 = 3 / 4 := by
  norm_num [ParallelTiming.weakEfficiency, timings]

-- The same data can have superlinear measured speedup and subideal weak efficiency.
example : (2 : ℝ) < timings.speedup 3 2 ∧ timings.weakEfficiency 3 2 < 1 := by
  norm_num [ParallelTiming.speedup, ParallelTiming.weakEfficiency, timings]

example (n : ℕ) :
    timings.speedup n 1 = 1 ∧ timings.strongEfficiency n 1 = 1 ∧
      timings.weakEfficiency n 1 = 1 := by
  simp
