/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PluralityConstructiveControlDeletingCandidates

/-! # Tests for plurality control by deleting candidates -/

namespace MetaMathlibExt.Complexity.NPComplete.PluralityConstructiveControlDeletingCandidates

open MetaMathlibExt.BitstringEncoding

-- The two candidates tie until candidate 1 is removed.
private def tied : PluralityConstructiveControlDeletingCandidatesInstance :=
  (2, 0, [[0, 1], [1, 0]], 1)

example : verify (bitEncode tied, bitEncode ([1] : List ℕ)) = true := by decide +kernel
example : verify (bitEncode tied, []) = false := by decide +kernel
example : verify (bitEncode tied, bitEncode ([0] : List ℕ)) = false := by decide +kernel
example : verify (bitEncode tied, [true]) = false := by decide +kernel
example : verify ([true], []) = false := by decide +kernel

-- With no voters, the budget must cover every rival, even though the certificate is empty.
example : check ((1000, 1, [], 999), []) = true := by decide
example : check ((1000, 1, [], 998), []) = false := by decide
example : check ((2, 0, [[0, 0]], 1), [1]) = false := by decide

-- Deleting both vertices works for the edgeless graph but not for the single-edge graph.
example : check (election 2 2 [], [0, 1]) = true := by decide +kernel
example : check (election 2 2 [(0, 1)], [0, 1]) = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.PluralityConstructiveControlDeletingCandidates
