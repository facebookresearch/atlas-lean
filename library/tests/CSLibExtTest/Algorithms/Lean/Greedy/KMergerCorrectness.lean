/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.KMergerCorrectness
import Mathlib.Data.List.Sort

/-! # Tests of the successive batches of a k-merger -/

namespace Cslib.Algorithms.Lean.KMerger.Tests

/-- The first call from the empty state returns the first `batch h` records of the merge. -/
example {α : Type*} [LinearOrder α] (h : ℕ) (inputs : Streams α (arity h))
    (hSorted : ∀ i, (inputs i).Pairwise (· ≤ ·)) :
    (invoke h (empty α h) inputs).1 =
      ((List.ofFn inputs).flatten.mergeSort (fun a b => decide (a ≤ b))).take (batch h) := by
  simpa [repeatCalls] using invoke_eq_take_drop_mergeSort h 0 inputs hSorted

/-- Two calls from the empty state return the first `2 * batch h` records of the merge. -/
example {α : Type*} [LinearOrder α] (h : ℕ) (inputs : Streams α (arity h))
    (hSorted : ∀ i, (inputs i).Pairwise (· ≤ ·)) :
    (repeatCalls (invoke h) 2 (empty α h) inputs).1 =
      ((List.ofFn inputs).flatten.mergeSort (fun a b => decide (a ≤ b))).take
        (2 * batch h) := by
  have h0 := invoke_eq_take_drop_mergeSort h 0 inputs hSorted
  have h1 := invoke_eq_take_drop_mergeSort h 1 inputs hSorted
  simp only [repeatCalls, List.append_nil] at h0 h1 ⊢
  rw [h0, h1, Nat.two_mul, List.take_add, Nat.zero_mul, List.drop_zero, Nat.one_mul]

/-- Four streams of 18 consecutive records each, in increasing order: the first left child,
which reads streams 0 and 1, runs out during the first call. -/
private def blocks : Streams ℕ (arity 1) := fun i => (List.range 18).map (i.val * 18 + ·)

/-- The second call of the height-one merger on `blocks` returns the last 8 of the 72 records:
fewer than `batch 1 = 64` remain. -/
example :
    let prior := repeatCalls (invoke 1) 1 (empty ℕ 1) blocks
    (invoke 1 prior.2.1 prior.2.2).1 = [64, 65, 66, 67, 68, 69, 70, 71] := by
  have hflat : (List.ofFn blocks).flatten = List.range 72 := by decide
  have hcall := invoke_eq_take_drop_mergeSort 1 1 blocks (by decide)
  rw [hflat, List.mergeSort_eq_self _ List.pairwise_le_range] at hcall
  exact hcall.trans (by decide)

/-- The hypothesis that the inputs are sorted is needed: on the streams `[2, 1]` and `[]`, the
first call's output is not sorted, whereas every slice of a merge sort is. -/
example : ¬ (invoke 0 (empty ℕ 0) fun i => if i.val = 0 then [2, 1] else []).1.Pairwise
    (· ≤ ·) := by
  decide

end Cslib.Algorithms.Lean.KMerger.Tests
