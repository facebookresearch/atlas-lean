/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.RestrictedBlockDnf
import Mathlib.Tactic

/-! # All ternary restrictions of two disjoint two-bit terms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.4.3, Theorem 7.29, p. 237, and §7.8, Problem 7.4(2), pp. 270–271.
The exact enumerations below test the restriction formulas, not examples from the book.
-/

open RestrictedBlockDnf Finset
private abbrev Mask := Fin 2 → Fin 2 → Option Bool

-- At u=1/3 all 81 restrictions have equal mass. Counting by *all* completions gives 17
-- forced true, 25 forced false, and 39 nonconstant, not the distribution on 16 Boolean inputs.
example : #{r : Mask | ∀ x, eval r x = true} = 17 ∧ #{r : Mask | ∀ x, eval r x = false} = 25 ∧
    #{r : Mask | (∃ x, eval r x = true) ∧ (∃ x, eval r x = false)} = 39 := by decide +kernel

-- The nine ternary states of a term of width two give live widths 0,1,2 with counts 1,2,1.
-- Five others are killed; they must not be counted as live width zero.
example : ∀ j : Fin 3,
    #{r : Fin 2 → Option Bool | live r = true ∧ (free r).card = j.val} = ![1, 2, 1] j :=
  by decide +kernel

-- With one term reduced to a single literal and the other left intact, success on 10 of 16
-- uniform fillings gives 5/8, not the unrestricted 7/16.
private def twoWidths : Mask := ![![some true, none], ![none, none]]
example : #{x | eval twoWidths x = true} = 10 ∧
    #{x | eval (fun _ : Fin 2 => fun _ : Fin 2 => none) x = true} = 7 := by decide +kernel

-- The empty disjunction and a surviving zero-width term have opposite verdicts.
example : (∀ (r : Fin 0 → Fin 2 → Option Bool) x, eval r x = false) ∧
    (∀ (r : Fin 1 → Fin 0 → Option Bool) x, eval r x = true) := by decide +kernel
