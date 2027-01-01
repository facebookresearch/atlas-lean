/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ErasureWitnessUnionLaw
import Mathlib.Tactic

/-! # Exact reliability of erasure ambiguity witnesses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan discusses Hamming ambiguity under substitutions. The finite union formula here is for independent coordinate erasures and arbitrary, possibly overlapping, disagreement supports. -/

open MathlibExt.InformationTheory.ErasureWitnessUnionLaw Finset
namespace ErasureWitnessUnionLawTest
-- With independent erasures of probabilities 1/2 and 1/4, the two singleton witnesses
-- survive together with probability 1/8. Unique decoding against just these two competitors has
-- probability 3/8, not 1/4.
private noncomputable def p (i : Bool) : ℝ := if i then 1/4 else 1/2
example : mass p (fun _ ↦ false) = 3/8 ∧ mass p (fun _ ↦ true) = 1/8 := by
  norm_num [mass,MathlibExt.Probability.RandomBernoulliMatrices.wWeight,p,Fintype.prod_bool]
end ErasureWitnessUnionLawTest
