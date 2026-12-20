/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DyckReturnWalks

/-! # Returning labels need not retrace distinct vertices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.5, Problem 4.4(1)–(2), p. 123. These examples test the
fixed-start refinement on loops and parallel ports, not a girth or infinite-tree assumption. -/

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap.DyckReturn DyckStep

private def loops : RotationMap Unit Bool where
  rot p := ((), !p.2)
  rot_rot := by rintro ⟨⟨⟩, a⟩; simp

-- Same starting point and colors; the two shapes produce different words of darts.
example : emit loops false () [] [U, U, D, D] [false, true] = [false, false, true, true] ∧
    emit loops false () [] [U, D, U, D] [false, true] = [false, true, true, false] := by
  decide +kernel

private def parallel : RotationMap Bool (Fin 3) where
  rot p := (!p.1, p.2)
  rot_rot := by rintro ⟨v, a⟩; simp

example : (returns parallel true 4).card = 81 ∧ (returns parallel false 3).card = 0 ∧
    (returns parallel false 0).card = 1 := by decide +kernel

example : 12 ≤ (returns parallel true 4).card := by
  have h := catalan_returns parallel true 1
  convert h using 1; decide +kernel

example : (parallel.adjMatrix ^ 4) true true = 81 := by
  rw [diagonal_count]; exact_mod_cast (show (returns parallel true 4).card = 81 by decide +kernel)
