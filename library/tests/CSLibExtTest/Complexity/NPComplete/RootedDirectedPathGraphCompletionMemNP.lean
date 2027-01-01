/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletionMemNP

/-! # Certificates for rooted directed path graph completion -/

namespace CSLibExtTest.Complexity.NPComplete.RootedDirectedPathGraphCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletion

private theorem verify_encoded (i : RootedDirectedPathGraphCompletionInstance) (c : Cert) :
    verify (bitEncode i, bitEncode c) = decide (Accept i c) := by
  rw [Bool.eq_iff_iff, verify_iff]
  simp

private def star (k : ℕ) : RootedDirectedPathGraphCompletionInstance := (1000, [(0, 1), (0, 2)], k)

-- The centre runs from the root to its child, and each leaf stays at one of these two nodes. The
-- other 997 vertices need no rows.
private def rows : List Row := [(0, 0, [0, 1]), (1, 0, [0]), (2, 1, [0, 1])]

example : verify (bitEncode (star 0), bitEncode (([], rows) : Cert)) = true := by
  rw [verify_encoded]; decide

-- Three paths at the root also join the leaves. That edge must be listed and within the budget.
private def triangle : List Row := [(0, 0, [0]), (1, 0, [0]), (2, 0, [0])]

example : verify (bitEncode (star 1), bitEncode (([(1, 2)], triangle) : Cert)) = true := by
  rw [verify_encoded]; decide

example : verify (bitEncode (star 0), bitEncode (([(1, 2)], triangle) : Cert)) = false := by
  rw [verify_encoded]; decide

example : verify (bitEncode (star 1), bitEncode (([], triangle) : Cert)) = false := by
  rw [verify_encoded]; decide

-- The centre does not meet the second leaf.
example : verify (bitEncode (star 0),
    bitEncode (([], [(0, 0, [0]), (1, 0, [0]), (2, 1, [0, 1])]) : Cert)) = false := by
  rw [verify_encoded]; decide

-- The second leaf has no row.
example : verify (bitEncode (star 0),
    bitEncode (([], [(0, 0, [0]), (1, 0, [0])]) : Cert)) = false := by
  rw [verify_encoded]; decide

-- No chain contains the root.
example : verify (bitEncode (star 1),
    bitEncode (([(1, 2)], [(0, 1, [1]), (1, 1, [1]), (2, 1, [1])]) : Cert)) = false := by
  rw [verify_encoded]; decide

-- The chain of the first leaf misses its apex.
example : verify (bitEncode (star 0),
    bitEncode (([], [(0, 0, [0, 1]), (1, 1, [0]), (2, 0, [0])]) : Cert)) = false := by
  rw [verify_encoded]; decide

-- The centre and the second leaf share the label `2` but disagree below it.
example : verify (bitEncode (star 0),
    bitEncode (([], [(0, 0, [0, 1, 2]), (1, 1, [0, 1]), (2, 2, [0, 2])]) : Cert)) = false := by
  rw [verify_encoded]; decide

-- An edge listed in both orientations is malformed.
example : verify (bitEncode ((2, [(0, 1), (1, 0)], 0) : RootedDirectedPathGraphCompletionInstance),
    bitEncode (([], [(0, 0, [0]), (1, 0, [0])]) : Cert)) = false := by
  rw [verify_encoded]; decide

example : verify ([], bitEncode (([], rows) : Cert)) = false := by decide
example : verify (bitEncode (star 0), []) = false := by decide

end CSLibExtTest.Complexity.NPComplete.RootedDirectedPathGraphCompletionMemNP
