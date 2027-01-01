/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CommonCenterThreeBinaryWords
import Mathlib.Tactic

/-! # Common centers of three binary words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan uses the two-word overlap test for ordinary open Hamming balls. The simultaneous three-parent construction for closed integer budgets and the failure for four parents are local. -/

open MathlibExt.InformationTheory.CommonCenterThreeBinaryWords
namespace CommonCenterThreeBinaryWordsTest
private abbrev W := Fin 3 → Bool
private def x : W := ![false,false,false]
private def y : W := ![true,true,false]
private def z : W := ![true,false,true]
private def t : W := ![false,true,true]
-- Every pair here is at distance two. Three unit balls share a center, but adding the
-- fourth parent removes all centers, despite leaving every pairwise budget test satisfied.
example : ∃ u, hammingDist x u ≤ 1 ∧ hammingDist y u ≤ 1 ∧ hammingDist z u ≤ 1 := by
  decide +kernel
example : ¬∃ u, hammingDist x u ≤ 1 ∧ hammingDist y u ≤ 1 ∧ hammingDist z u ≤ 1 ∧
    hammingDist t u ≤ 1 := by
  decide +kernel
end CommonCenterThreeBinaryWordsTest
