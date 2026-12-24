/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BernoulliTailCompression
import Mathlib.Tactic

/-! # Interior balancing need not give identical biases at every trial

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §8.1, Definition 8.3, p. 288, allows different means. These finite tail comparisons are tests of the compression proved here. -/

open ProbabilityTheory.BernoulliTailCompression Finset

namespace BernoulliTailCompressionTest

-- Each coordinate chooses one of four equally likely labels. The sum of the three
-- numerators is six for both profiles, but maximizing the middle tail favors a zero trial.
private def balanced : Fin 3 → Fin 5 := ![2,2,2]
private def boundary : Fin 3 → Fin 5 := ![0,3,3]
private def hits (a : Fin 3 → Fin 5) (h : ℕ) :=
  (univ.filter fun w : Fin 3 → Fin 4 ↦ h ≤ successes a w).card

example : hits balanced 2 = 32 ∧ hits boundary 2 = 36 ∧
    hits balanced 3 = 8 ∧ hits boundary 3 = 0 := by decide +kernel

example : Compressed balanced ∧ Compressed boundary ∧
    ¬Compressed (![0,1,3] : Fin 3 → Fin 5) := by
  unfold Compressed; decide +kernel

-- An odd total can prevent all positive nonconstant probabilities from being identical.
-- With two trials the all-success maximum at total three is achieved by (1,2), not (0,3).
example : (∀ a : Fin 2 → Fin 5, (∑ i, (a i).val) ≤ 3 →
    (univ.filter (fun w : Fin 2 → Fin 4 ↦ 2 ≤ successes a w)).card ≤ 2) ∧
    (univ.filter fun w : Fin 2 → Fin 4 ↦ 2 ≤ successes (![1,2] : Fin 2 → Fin 5) w).card = 2 := by
  decide +kernel

end BernoulliTailCompressionTest
