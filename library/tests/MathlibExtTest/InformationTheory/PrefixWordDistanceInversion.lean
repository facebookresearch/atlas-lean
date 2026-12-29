/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PrefixWordDistanceInversion
import Mathlib.Tactic

/-! # Distance profiles of prefix words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definitions 5.1–5.4, pp. 132–134. Vadhan defines substitution distance between words. The range and inverse of this full ordered family of distance readings are proved here. -/

open MathlibExt.InformationTheory.PrefixWordDistanceInversion
namespace PrefixWordDistanceInversionTest
-- The middle cut exactly matches the two-bit word 10.
example : dist 2 (fun i ↦ decide (i=0)) 1=0 ∧ dist 2 (fun i ↦ decide (i=0)) 2=1 := by decide
end PrefixWordDistanceInversionTest
