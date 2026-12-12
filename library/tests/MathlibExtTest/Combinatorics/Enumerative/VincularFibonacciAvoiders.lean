/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.VincularFibonacciAvoiders
import Mathlib.Data.Fintype.Perm

/-! # The first length where classical and vincular avoidance give different counts -/

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

private def classical2143 : Fin 4 → Fin 4 := ![1, 0, 3, 2]
private noncomputable def separatedDescent : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective ![1, 3, 0, 4, 2] (by decide)

-- The subsequence 2, 1, 5, 3 (one-based values) is classical 2143. Its first two
-- positions are separated. There is no other occurrence that makes them adjacent.
example : HasPattern separatedDescent classical2143 ∧ ¬ HasPattern separatedDescent pat321 ∧
    ¬ HasVincular2143 separatedDescent := by
  unfold HasVincular2143
  decide +kernel

example : Nat.card {p : Equiv.Perm (Fin 5) // ¬ HasPattern p pat321 ∧ ¬ HasVincular2143 p} =
    34 := by
  unfold HasVincular2143
  rw [Nat.card_eq_fintype_card]
  decide +kernel

-- Requiring classical avoidance instead removes exactly one permutation at this length.
example : Nat.card {p : Equiv.Perm (Fin 5) // ¬ HasPattern p pat321 ∧ ¬ HasPattern p classical2143}
    = 33 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel
