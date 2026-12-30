/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Parallel.RenewableResourceLoad
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Examples of renewable resource load at coincident events -/

namespace Cslib.Algorithms.Lean.Parallel.Tests

open scoped NNReal

noncomputable section

private def durations : Fin 4 → ℝ≥0 := ![1, 2, 1, 0]
private def starts : Fin 4 → ℝ := ![0, -1, 1, 1]
private def demand (i : Fin 4) (k : Bool) : ℝ≥0 := if k then ![2, 3, 7, 11] i else 0

example : 1 ∈ activeSet durations starts (-1) := by
  norm_num [durations, starts]

example : 0 ∉ activeSet durations starts 1 := by
  norm_num [durations, starts]

example : 2 ∈ activeSet durations starts 1 := by
  norm_num [durations, starts]

example : 3 ∉ activeSet durations starts 1 :=
  notMem_activeSet_of_duration_eq_zero durations starts 3 rfl 1

example : resourceLoad durations starts demand true 0 = 5 := by
  simp only [resourceLoad, activeSet, Finset.sum_filter, Fin.sum_univ_succ]
  norm_num [durations, starts, demand]

-- Two jobs finish at 1. A job of demand 7 starts, and one of demand 11 starts and finishes.
example : resourceLoad durations starts demand true 1 -
    resourceLoad durations starts demand true 0 = 2 := by
  rw [resourceLoad_sub _ _ _ _ (by norm_num)]
  simp only [Finset.sum_filter, Fin.sum_univ_succ]
  norm_num [durations, starts, demand]

example : resourceLoad durations starts demand false 1 = 0 := by
  simp [resourceLoad, demand]

example : resourceLoad (fun _ : Unit => 1 / 2) (fun _ => 0)
    (fun _ _ => 1 / 3) false (1 / 4) = 1 / 3 := by
  norm_num [resourceLoad, activeSet, Finset.univ_unique]

example : resourceLoad (fun _ : Unit => 1) (fun _ => 0) (fun _ _ => 1) true 1 = 0 := by
  apply resourceLoad_eq_zero_of_activeSet_eq_empty
  ext
  simp

example : resourceLoad (I := Empty) Empty.elim Empty.elim Empty.elim true 0 = 0 :=
  resourceLoad_of_isEmpty _ _ _ _ _

example : resourceLoad (fun _ : Fin 2 => 1) (fun _ => 0) (fun _ _ => 1) false 0 = 2 := by
  simpa [slotLoad] using resourceLoad_eq_slotLoad (fun _ _ => 1) (fun _ : Fin 2 => 1) (fun _ => 0)
    false (fun _ => rfl) 0

end

end Cslib.Algorithms.Lean.Parallel.Tests
