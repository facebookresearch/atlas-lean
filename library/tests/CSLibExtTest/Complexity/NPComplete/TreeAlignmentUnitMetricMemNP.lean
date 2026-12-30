/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TreeAlignmentUnitMetricMemNP

/-! # Tests for the TREE ALIGNMENT verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.TreeAlignmentUnitMetric

open BitstringEncoding

example : treeAlignmentUnitMetricDec ∈ Cslib.Complexity.NP := treeAlignmentUnitMetric_mem_NP

-- A root `0` with the leaves `1` and `2`, labelled `[0]` and `[1, 1]`, over two letters.
private def cherry (K : ℕ) : TreeAlignmentUnitMetricInstance :=
  (2, [0, 0], [(1, [0]), (2, [1, 1])], K)

-- The root label `[1]` costs a substitution on one edge and an insertion on the other.
private def middle : Certificate := ([1], [[([0], [1])], [([1], [1]), ([1], [])]])

example : verify (bitEncode (cherry 2), bitEncode middle) = true := by decide

example : verify (bitEncode (cherry 1), bitEncode middle) = false := by decide

-- The second rows must spell the label of the parent, and the first rows the leaf labels.
example : check (cherry 9) ([0], middle.2) = false := by decide

example : check (cherry 9) ([1], [[([1], [1])], [([1], [1]), ([1], [])]]) = false := by decide

example : check (cherry 9) ([1], [[([0], [1])]]) = false := by decide

-- A column holds at most one letter in each row, so it cannot replace two letters at once.
example : check (cherry 9) ([1], [[([0], [1])], [([1, 1], [1])]]) = false := by decide

-- The labels are words over the alphabet.
example : check (cherry 9) ([2], [[([0], [2])], [([1], [2]), ([1], [])]]) = false := by decide

-- The root `0` has the children `1` and `2`, and `1` has the children `3` and `4`.
private def nested (K : ℕ) : TreeAlignmentUnitMetricInstance :=
  (3, [0, 0, 1, 1], [(2, [0]), (3, [0, 1]), (4, [0, 2])], K)

private def nestedCertificate : Certificate :=
  ([0], [[([0], [0])], [([0], [0])], [([0], [0]), ([1], [])], [([0], [0]), ([2], [])]])

example : check (nested 2) nestedCertificate = true := by decide

example : check (nested 1) nestedCertificate = false := by decide

-- A single vertex is a leaf, and its label is given.
example : check (2, [], [(0, [1])], 0) ([1], []) = true := by decide

example : check (2, [], [(0, [1])], 0) ([], []) = false := by decide

-- Malformed instances: one letter, a vertex with one child, a leaf named twice, a leaf not named.
example : formed (1, [0, 0], [(1, []), (2, [])], 0) = false := by decide

example : formed (2, [0], [(1, [])], 0) = false := by decide

example : formed (2, [0, 0], [(1, []), (1, []), (2, [])], 0) = false := by decide

example : formed (2, [0, 0], [(1, [])], 0) = false := by decide

-- Truncated encodings are rejected.
example : verify ([true], bitEncode middle) = false := by decide

example : verify (bitEncode (cherry 2), [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.TreeAlignmentUnitMetric
