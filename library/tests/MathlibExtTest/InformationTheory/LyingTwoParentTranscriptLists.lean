/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LyingTwoParentTranscriptLists
import Mathlib.Tactic

/-! # Robust parent-hit lists for mixed transcripts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7, pp. 162–163. Vadhan asks for queries whose replies can come from either secret. Here the question table and transcript are fixed, the two parents are distinct, and adversarial corruptions are charged. No efficient list-finding algorithm is attributed to the book. -/

open MathlibExt.InformationTheory.LyingTwoParentTranscriptLists
namespace LyingTwoParentTranscriptListsTest
-- The parents agree on a wrong symbol at the first position and differ at the second.
-- Exactly one lie is forced although the all-true report is not either parent's word.
private def A (x i : Bool) := x && i
example : lies A (fun _ ↦ true) true false=1 := by decide +kernel
end LyingTwoParentTranscriptListsTest
