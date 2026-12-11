/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairwiseSeedAgreementDefect
import Mathlib.Tactic

/-! # Equality and slack in the seed-size bound

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.5(3), p. 75. Vadhan asks for a lower bound on the number of equally likely seeds. The per-seed second-moment identity, unequal weights and equality conditions are derived here. -/

open MathlibExt.Probability.PairwiseSeedAgreementDefect Finset
namespace PairwiseSeedAgreementDefectTest
-- Two independent fair bits (uniform seed in Bool × Bool) and their parity form three pairwise
-- independent outputs. The seed count four attains 1+3(2-1). Every distinct pair of seed rows
-- agrees in exactly one place.
private def H (s : Bool × Bool) : Fin 3 → Bool := ![s.1,s.2,xor s.1 s.2]
example : ∀ i j : Fin 3, i ≠ j → ∀ a b : Bool, #{s : Bool × Bool | H s i=a ∧ H s j=b} = 1 := by
  decide +kernel
example : ∀ s t : Bool × Bool, s ≠ t → #{i : Fin 3 | H s i=H t i} = 1 := by decide +kernel
example : score H (false,true) (true,true) = 0 ∧ score H (true,true) (true,true) = 4 := by
  norm_num [score,H,Fin.sum_univ_succ]
end PairwiseSeedAgreementDefectTest
