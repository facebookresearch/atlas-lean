/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AdversarialTicketChoiceDistance
import Mathlib.Tactic

/-! # Adversarial selection among independent tickets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §2.2.3, independent repetitions, pp. 22–23. Vadhan characterizes statistical distance by events and discusses repetitions. The sharp distortion from postselecting one available output is derived here. -/

open MathlibExt.Probability.AdversarialTicketChoiceDistance Finset
namespace AdversarialTicketChoiceDistanceTest
-- Two independent fair bits: return a one whenever at least one is available. Exactly
-- three of four inputs then yield one instead of the unbiased two of four.
private def pick (u : Fin 2 → Bool) : Fin 2 := if u 0 then 0 else 1
example : selected (r := 1) (id : Bool → Bool) pick {true} = 3 := by
  unfold selected
  convert (by decide +kernel : #{u : Fin 2 → Bool | u (pick u) = true} = 3) using 2
  ext u; simp
end AdversarialTicketChoiceDistanceTest
