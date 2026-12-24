/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SlidingWeightWordAmbiguity
import Mathlib.Tactic

/-! # Ambiguity of sliding Hamming-weight measurements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, finite codewords and received coordinates, pp. 132–134. Vadhan defines finite words and coordinate errors. The overlapping weight-only observation model and its ambiguity criterion are proved here. -/

open MathlibExt.InformationTheory.SlidingWeightWordAmbiguity
namespace SlidingWeightWordAmbiguityTest
-- Constant blocks 01 and 10 both report one across their boundary.
example : weight id (fun _ : Unit ↦ ![0,1]) () 1=1 ∧
    weight id (fun _ : Unit ↦ ![1,0]) () 1=1 := by decide
end SlidingWeightWordAmbiguityTest
