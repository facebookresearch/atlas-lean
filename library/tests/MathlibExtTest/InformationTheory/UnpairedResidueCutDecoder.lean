/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnpairedResidueCutDecoder
import Mathlib.Tactic

/-! # Cut obstructions for unpaired clock residues

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan defines relative distance between indexed words. Recovery from unlabelled local pairs at surviving divisors is derived here. -/

namespace UnpairedResidueCutDecoderTest
open MathlibExt.InformationTheory.UnpairedResidueCutDecoder Finset

-- Both clocks are distinguished at each meter, yet the pair can be spliced.
example : same {6,10} 1 3 13 21 := by
  intro i m; simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl <;> decide

end UnpairedResidueCutDecoderTest
