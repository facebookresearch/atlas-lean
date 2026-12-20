/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnknownCoinLayerExtraction
import Mathlib.Tactic

/-! # Bias-independent extraction by Hamming layers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.1, p. 168 and Definition 6.2, p. 169. Vadhan discusses independent biased bits and defines deterministic extraction. The exact conditional fair-bit criterion with an abort outcome for a common unknown bias is derived here. -/

open MathlibExt.Probability.UnknownCoinLayerExtraction Finset
namespace UnknownCoinLayerExtractionTest
-- Two independent tosses: split the mixed layer between the two bit labels and abort on
-- equal outcomes. At odds three, each label has unnormalized mass three; two words abort.
private def heads (s : Bool × Bool) : Fin 3 := ⟨s.1.toNat+s.2.toNat,by cases s with
  | mk a b => cases a <;> cases b <;> decide⟩
private def out (s : Bool × Bool) : Option Bool := if s.1=s.2 then none else some s.1
example : mass heads out 3 true = 3 ∧ mass heads out 3 false = 3 := by
  norm_num [mass,heads,out,Fintype.sum_prod_type,Fintype.sum_bool]
end UnknownCoinLayerExtractionTest
