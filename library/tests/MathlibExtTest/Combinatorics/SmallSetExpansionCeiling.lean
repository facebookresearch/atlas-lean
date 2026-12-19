/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SmallSetExpansionCeiling
import Mathlib.Tactic

/-! # Witness growth in a disconnected graph and on a cycle

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §4.5, Problem 4.3, p. 122, asks for an expansion ceiling. The examples test the finite selection rule proved here. -/

namespace SmallSetExpansionCeilingTest
open Combinatorics.SmallSetExpansionCeiling Finset

private def cross : Fin 4 ≃ Fin 4 := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
private def ports : (Fin 4 × Bool) ≃ (Fin 4 × Bool) where
  toFun z := (if z.2 then cross z.1 else z.1,z.2)
  invFun z := (if z.2 then cross.symm z.1 else z.1,z.2)
  left_inv := by rintro ⟨x,b⟩; cases b <;> simp
  right_inv := by rintro ⟨x,b⟩; cases b <;> simp

-- After 0 the algorithm skips 1 in favor of vertex 2, which reuses both targets.
-- Once the first component is exhausted, it starts the other one at 1.
example : chain ports 1 = {0} ∧ chain ports 2 = {0,2} ∧ chain ports 3 = {0,1,2} ∧
    (neighborhood ports (chain ports 2)).card = 2 ∧ (neighborhood ports (chain ports 3)).card = 4 :=
  by decide +kernel

-- In the cyclic example three consecutive vertices reach exactly four distinct endpoints,
-- while a separated choice of three can reach all five.
example : (neighborhood (cyclic 5) {4,0,1}).card = 4 ∧
    (neighborhood (cyclic 5) {0,2,4}).card = 5 := by decide +kernel

example (S : Finset (ZMod 5)) (h : S.card = 3) : 4 ≤ (neighborhood (cyclic 5) S).card := by
  have hn : S.Nonempty := card_pos.mp (by omega)
  have hp : S ≠ univ := by intro eq; rw [eq] at h; norm_num at h
  have hs := cyclic_lower 5 S hn hp; omega

end SmallSetExpansionCeilingTest
