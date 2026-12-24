/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BoundedLabelGuessingFrontier
import Mathlib.Tactic

/-! # Guessing power of a bounded disclosure

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, Definition 6.9, p. 173; §6.4, Problem 6.7, pp. 206–207. Vadhan asks about average min-entropy. This optimum over arbitrary bounded-alphabet disclosures is derived here as a one-guess statement, not as a fixed-channel entropy identity. -/

open MathlibExt.Probability.BoundedLabelGuessingFrontier Finset
namespace BoundedLabelGuessingFrontierTest
-- Two bit labels can recover the two most likely atoms of weights 5 and 3, but not the
-- last atom of weight 2. Misrouting even half the second atom sacrifices 1.5 units.
private def p : Fin 3 → ℝ := ![5,3,2]
private noncomputable def q (i : Fin 3) (b : Bool) : ℝ := if i=1 then 1/2 else if b then 0 else 1
private def d (b : Bool) : Fin 3 := if b then 1 else 0
example : success p q d = 13/2 := by norm_num [success,p,q,d,Fin.sum_univ_succ,Fintype.sum_bool]
end BoundedLabelGuessingFrontierTest
