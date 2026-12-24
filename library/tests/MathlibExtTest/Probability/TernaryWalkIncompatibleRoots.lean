/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TernaryWalkIncompatibleRoots
import Mathlib.Tactic

/-! # Incompatible roots of a ternary walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3, §2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan gives a forward mixing bound for regular walks. Existence of a shorter homogeneous step law on a three-cycle is studied here. -/

namespace TernaryWalkIncompatibleRootsTest
open MathlibExt.Probability.TernaryWalkIncompatibleRoots

example : possible 3 (1/8) ∧ ¬ possible 6 (1/8) := by
  have h := incompatible (t := 1/2) (by norm_num) (by norm_num)
  norm_num at h
  exact h

end TernaryWalkIncompatibleRootsTest
