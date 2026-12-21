/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTreesMemNP

/-!
# Minimum latency on weighted trees: verifier tests

A walk on two branches must return through the root. Its first visit there, not the
later one, contributes to the latency. Also test an isolated root and malformed inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumLatencyWeightedTreesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees

private def fork (K : ℕ) : MinimumLatencyWeightedTreesInstance :=
  (3, [(1, 0, 2), (0, 2, 3)], 0, K)

private def tour : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (1, 2, 0), (0, 4, 0), (2, 7, 0)]

private def times : List (ℕ × ℕ × ℕ) := [(0, 0, 9), (1, 2, 9), (2, 7, 7)]

example : minimumLatencyWeightedTreesDec (bitEncode (fork 9)) = true := by
  simp only [minimumLatencyWeightedTreesDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact check_sound (W := tour) (D := times) (by decide)

example : verify (bitEncode (fork 9), bitEncode (tour, times)) = true := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
    rawCheck_eq (bitDecode_bitEncode (fork 9)) (bitDecode_bitEncode (tour, times))]
  decide

example : check (fork 8) tour times = false := by decide

-- A forged earlier visit, even with internally consistent sums.
example : check (fork 8) tour [(0, 0, 8), (1, 2, 8), (2, 6, 6)] = false := by decide

example : check (3, [(1, 0, 2), (0, 2, 3), (2, 0, 3)], 0, 9) tour times = false := by decide

example : check (1, [], 0, 0) [(0, 0, 0)] [(0, 0, 0)] = true := by decide

example : minimumLatencyWeightedTreesDec [] = false := by
  have h : bitDecode (α := MinimumLatencyWeightedTreesInstance) [] = none := rfl
  simp [minimumLatencyWeightedTreesDec, h]

example : minimumLatencyWeightedTreesDec ∈ Cslib.Complexity.NP :=
  minimumLatencyWeightedTrees_mem_NP

end CSLibExtTest.Complexity.NPComplete.MinimumLatencyWeightedTreesMemNP
