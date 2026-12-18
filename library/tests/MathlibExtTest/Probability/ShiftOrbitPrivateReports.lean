/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ShiftOrbitPrivateReports
import Mathlib.Tactic

/-! # Two-level orbit reports preserving all displacement distances

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2, p. 169. Vadhan compares finite laws by statistical difference. The simultaneous realization of translated comparison profiles under a likelihood-ratio cap is local. -/

namespace ShiftOrbitPrivateReportsTest
open Finset

-- At ratio cap three, choose fairly between two masks on the four phases. The two
-- distances are not the same; flipping the starting phase changes neither of them.
private def mass (s i : Fin 4) (q : Bool) : ℚ :=
  let k := i+s
  if (if q then k.val % 2 = 0 else k.val < 2) then 3/16 else 1/16

private def gap (i d : Fin 4) : ℚ := ∑ q : Bool, ∑ s : Fin 4, |mass s i q - mass s (i+d) q|

example : ∀ i : Fin 4, gap i 1 = 3/4 ∧ gap i 2 = 1/2 := by
  intro i; fin_cases i <;> norm_num [gap,mass,Fin.sum_univ_succ,Fintype.sum_bool,Fin.reduceFinMk]

end ShiftOrbitPrivateReportsTest
