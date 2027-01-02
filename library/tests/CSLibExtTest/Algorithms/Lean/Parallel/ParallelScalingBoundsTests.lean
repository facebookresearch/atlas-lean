/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Parallel.ParallelScalingBounds
import Mathlib.Tactic.NormNum

/-! # The two model branches and the unrestricted timing table -/

open Cslib.Algorithms.Lean.Parallel

example (T : ParallelTiming) (n : ℕ) (p : ℕ+)
    (h : T.elapsed n p = T.elapsed n 1 / (p : ℕ)) :
    T.speedup n p ≤ (p : ℕ) ∧ T.strongEfficiency n p ≤ 1 := by
  refine T.speedup_scaling_protocols n p 0 ⟨le_rfl, zero_le_one⟩ (.inl ?_)
  rw [h, sub_zero, zero_add, ← mul_div_assoc, mul_one]

example (T : ParallelTiming) (n : ℕ) :
    T.speedup n 1 ≤ ((1 : ℕ+) : ℕ) ∧ T.strongEfficiency n 1 ≤ 1 := by
  refine T.speedup_scaling_protocols n 1 1 ⟨zero_le_one, le_rfl⟩ (.inr ?_)
  simp

example (T : ParallelTiming) (n : ℕ) (p : ℕ+) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h : T.elapsed ((p : ℕ) * n) 1 =
      T.elapsed ((p : ℕ) * n) p * (s + (p : ℕ) * (1 - s))) :
    T.speedup ((p : ℕ) * n) p ≤ (p : ℕ) :=
  (T.speedup_scaling_protocols _ p s hs (.inr h)).1

example : ∃ T : ParallelTiming, 2 < T.speedup 1 2 := by
  let T : ParallelTiming :=
    ⟨fun _ p => if p = 1 then 4 else 1, by intros; split <;> norm_num⟩
  refine ⟨T, ?_⟩
  norm_num [T, ParallelTiming.speedup, show (2 : ℕ+) ≠ 1 by decide]
