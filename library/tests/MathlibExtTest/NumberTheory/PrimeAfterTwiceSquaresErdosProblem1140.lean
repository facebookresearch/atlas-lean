/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeAfterTwiceSquaresErdosProblem1140
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for prime shifts by twice a square

The small cases distinguish the strict cutoff from a non-strict one and test the shift at zero.
The example at 199 checks every allowed shift. The final example applies
`infinitelyManyTwiceSquareShiftsPrime_refuted` to deduce finiteness of the set of admissible `n`.
-/

namespace MathlibExtTest.NumberTheory.PrimeAfterTwiceSquaresErdosProblem1140

open MathlibExt.NumberTheory.PrimeAfterTwiceSquaresErdosProblem1140Wanted

example : ¬ AllTwiceSquareShiftsPrime 0 := fun h => (Nat.lt_irrefl 0) h.1

example : AllTwiceSquareShiftsPrime 2 := by
  refine ⟨by decide, fun x hx => ?_⟩
  have he : x = 0 := by nlinarith [Nat.le_mul_self x]
  subst x
  decide

example : ¬ AllTwiceSquareShiftsPrime 3 := by
  intro h
  exact (by decide : ¬ Nat.Prime 1) (h.2 1 (by decide))

example : AllTwiceSquareShiftsPrime 5 := by
  refine ⟨by decide, fun x hx => ?_⟩
  have hb : x ≤ 1 := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left (show 2 ≤ x by omega) 2]
  interval_cases x <;> decide

example : ¬ AllTwiceSquareShiftsPrime 15 := by
  intro h
  exact (by decide : ¬ Nat.Prime 15) (by simpa using h.2 0 (by decide))

example : AllTwiceSquareShiftsPrime 199 := by
  refine ⟨by decide, fun x hx => ?_⟩
  have hb : x ≤ 9 := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left (show 10 ≤ x by omega) 2]
  interval_cases x <;> norm_num

example : {n : ℕ | AllTwiceSquareShiftsPrime n}.Finite := by
  by_contra h
  exact infinitelyManyTwiceSquareShiftsPrime_refuted h

end MathlibExtTest.NumberTheory.PrimeAfterTwiceSquaresErdosProblem1140
