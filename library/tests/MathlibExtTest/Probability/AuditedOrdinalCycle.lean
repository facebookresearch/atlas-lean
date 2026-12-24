/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AuditedOrdinalCycle
import Mathlib.Tactic

/-! # A cyclic ordinal comparison invisible to finite score audits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2, p. 169. Vadhan describes event tests for finite laws. The common-audit rational laws with a strict cycle of independent win margins are constructed here. -/

namespace AuditedOrdinalCycleTest
open MathlibExt.Probability.AuditedOrdinalCycle

-- Each ticket bank has size 24 and all six scores occur. Unnormalized win margins are six.
private def p (t : Bool) : Fin 3 → ℚ := if t then ![5,2,5] else ![4,4,4]
private def q (t : Bool) : Fin 3 → ℚ := if t then ![4,4,4] else ![5,2,5]
private def r (_ : Bool) : Fin 3 → ℚ := ![3,6,3]

example : margin p q = 6 ∧ margin q r = 6 ∧ margin r p = 6 := by
  norm_num [margin, p, q, r, Fin.sum_univ_succ]

end AuditedOrdinalCycleTest
