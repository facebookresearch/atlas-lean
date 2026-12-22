/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTreesMemNP

/-! # Tests for the three-tree agreement verifier -/

namespace CSLibExtTest.Complexity.NPComplete.MaximumAgreementSubtreeThreeTreesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees

example : maximumAgreementSubtreeThreeTreesDec ∈ Cslib.Complexity.NP :=
  maximumAgreementSubtreeThreeTrees_mem_NP

private def star : List (List ℕ) := [[0], [1], [2], [2, 1, 0]]

private def input (t : List (List ℕ)) (k : ℕ) :=
  bitEncode ((3, star, t, star, k) : MaximumAgreementSubtreeThreeTreesInstance)

private def cert (y : List ℕ) := bitEncode (([0, 1, 2], y) : List ℕ × List ℕ)

-- Repeated entries and clusters do not matter. Removing leaf 1 collapses the extra cluster
-- onto the singleton {0} and makes the singleton {1} disappear.
private def resolved : List (List ℕ) := [1, 0, 1] :: [2] :: star

example : verify (input resolved 2, cert [0, 2]) = true := by decide +kernel

-- The extra cluster does matter on the full leaf set.
example : verify (input resolved 2, cert [0, 1, 2]) = false := by decide +kernel

example : verify (input resolved 3, cert [0, 2]) = false := by decide +kernel

example : verify (input resolved 0, cert []) = true := by decide +kernel

-- Repeating a leaf cannot increase the size of the agreement set.
example : verify (input star 2, cert [0, 0]) = false := by decide +kernel

-- Malformed hierarchies must fail even when all restrictions are empty.
example : verify (input ([1, 2] :: resolved) 0, cert []) = false := by decide +kernel

example : verify (input ([3] :: star) 0, cert []) = false := by decide +kernel

example : verify ([], cert []) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.MaximumAgreementSubtreeThreeTreesMemNP
