/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SquareTorusReflectionOdd

open MetaMathlibExt

example {T : Type*} [Fintype T] [DecidableEq T] (n : ℕ) [NeZero n]
    (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) (hn : Odd n) :
    torusShiftSum n n (cellF n n) σ =
      n * (∑ d ∈ n.divisors, Nat.totient d *
        Fintype.card T ^ ((n ^ 2 - n) / Nat.lcm 2 d) * tileFixedCount σ d ^ (n / d)) :=
  squareTorus_f_odd n σ hσ hn

private def swapDesigns : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private theorem swapDesigns_sq : swapDesigns ^ 2 = 1 := by
  rw [swapDesigns, sq, Equiv.swap_mul_self]

-- The swap exchanges 0 and 1 but leaves 2 fixed, including under the third power.
example : tileFixedCount swapDesigns 1 = 1 := by decide
example : tileFixedCount swapDesigns 3 = 1 := by decide

-- The sole cell and sole shift force the use of the one fixed design.
example : torusShiftSum 1 1 (cellF 1 1) swapDesigns = 1 := by
  rw [torusShiftSum_cellF_eq_sum_card]
  decide

example : torusShiftSum 1 1 (cellF 1 1) swapDesigns = 1 := by
  rw [squareTorus_f_odd 1 swapDesigns swapDesigns_sq (by decide)]
  decide

-- For each horizontal shift, vertical shift zero gives three fixed cells and
-- three pairs (27 tilings); each nonzero vertical shift gives one 3-cycle and
-- one 6-cycle (3 tilings). The sum over the nine shifts is 3 * (27 + 3 + 3).
example : torusShiftSum 3 3 (cellF 3 3) swapDesigns = 99 := by
  rw [squareTorus_f_odd 3 swapDesigns swapDesigns_sq (by decide)]
  decide
