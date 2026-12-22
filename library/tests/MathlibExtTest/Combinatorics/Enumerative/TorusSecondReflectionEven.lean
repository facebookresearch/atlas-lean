/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.TorusSecondReflectionEven

/-! # Fixed-column and paired-column cases on small rectangular tori -/

open MetaMathlibExt

example {T : Type*} [Fintype T] [DecidableEq T] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    torusShiftSum 1 2 (cellR2F 1 2) σ = Fintype.card T + tileFixedCount σ 1 ^ 2 := by
  have h := rectangularTorus_r2f_even 1 2 σ hσ (by decide)
  norm_num [Nat.divisors_one] at h
  omega

example {T : Type*} [Fintype T] [DecidableEq T] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    torusShiftSum 2 4 (cellR2F 2 4) σ = 2 *
      ((Fintype.card T ^ 4 + Fintype.card T ^ 2 * tileFixedCount σ 1 ^ 4) +
       (Fintype.card T ^ 4 + Fintype.card T ^ 2 * tileFixedCount σ 2 ^ 2)) := by
  have h := rectangularTorus_r2f_even 2 4 σ hσ (by decide)
  have hd : (2 : ℕ).divisors = {1, 2} := by decide
  have hp : Nat.totient 2 = 1 := by decide
  norm_num [hd, hp, Finset.sum_insert, Nat.lcm_self] at h
  omega

-- The square case `squareTorus_r2f_even`.

private def swapDesigns : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private theorem swapDesigns_sq : swapDesigns ^ 2 = 1 := by
  rw [swapDesigns, sq, Equiv.swap_mul_self]

-- The swap exchanges 0 and 1 but leaves 2 fixed, including under even powers.
example : tileFixedCount swapDesigns 1 = 1 := by decide
example : tileFixedCount swapDesigns 2 = 3 := by decide

-- At the smallest even side length, the horizontal shift of order 1 contributes
-- 9 tilings at the even vertical shift and 1 at the odd one; the horizontal shift
-- of order 2 contributes 9 at each vertical shift. The closed form gives 2 * S = 56.
example : torusShiftSum 2 2 (cellR2F 2 2) swapDesigns = 28 := by
  have h : 2 * torusShiftSum 2 2 (cellR2F 2 2) swapDesigns = 56 := by
    rw [squareTorus_r2f_even 2 _ swapDesigns_sq (by decide)]
    decide +kernel
  omega

-- Direct enumeration over the four shifts agrees with the closed form.
example : torusShiftSum 2 2 (cellR2F 2 2) swapDesigns = 28 := by
  rw [torusShiftSum]
  decide +kernel

-- With no design fixed by the swap, an odd vertical shift (two fixed rows, no pairs
-- at n = 2) contributes only at the horizontal shift of order 2, through t_2 = 2;
-- the closed form gives 2 * S = 24.
example : torusShiftSum 2 2 (cellR2F 2 2) (Equiv.swap (0 : Fin 2) 1) = 12 := by
  have h : 2 * torusShiftSum 2 2 (cellR2F 2 2) (Equiv.swap (0 : Fin 2) 1) = 24 := by
    rw [squareTorus_r2f_even 2 _ (by simp [sq]) (by decide)]
    decide +kernel
  omega

-- At side length 4 with no fixed design, the divisor sum has three terms
-- (1 * 256 + 1 * 512 + 2 * 32); the closed form gives 2 * S = 3328.
example : torusShiftSum 4 4 (cellR2F 4 4) (Equiv.swap (0 : Fin 2) 1) = 1664 := by
  have h : 2 * torusShiftSum 4 4 (cellR2F 4 4) (Equiv.swap (0 : Fin 2) 1) = 3328 := by
    rw [squareTorus_r2f_even 4 _ (by simp [sq]) (by decide)]
    decide +kernel
  omega
