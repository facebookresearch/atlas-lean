/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.Plotkin

/-! # The Plotkin bound

A binary code of length `n` and minimum Hamming distance at least
`d`, with `n < 2d`, has at most `2d / (2d - n)` codewords. The proof
is the classical double count of the sum of pairwise distances.
This file covers roadmap package QCI-37 of the Atlas TCS canon
roadmap.

Source: M. Plotkin, "Binary codes with specified minimum distance",
IRE Transactions on Information Theory 6 (1960), 445--450.
-/

open Finset

/-- The Plotkin bound: a binary code of length `n` and minimum
Hamming distance at least `d`, with `n < 2d`, has at most
`2d / (2d - n)` codewords. -/
theorem plotkin_bound {n d : ℕ} (hd : n < 2 * d)
    (C : Finset (Fin n → Fin 2))
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    (C.card : ℝ) ≤ 2 * d / (2 * d - n) := by
  have hdn : (0 : ℝ) < 2 * d - n := sub_pos.2 (mod_cast hd)
  rw [le_div_iff₀ hdn]
  obtain rfl | hne := C.eq_empty_or_nonempty
  · simp
  -- Give each codeword `x` the sign `1` or `-1` according to `x i`. The square of the sum of signs
  -- counts the ordered pairs that agree at `i` minus those that differ, so at most half differ.
  have hcoord (i : Fin n) :
      2 * ∑ x ∈ C, ∑ y ∈ C, (if x i ≠ y i then 1 else 0 : ℝ) ≤ (C.card : ℝ) ^ 2 := by
    have hsign : ∀ a b : Fin 2, (if a = 0 then 1 else -1 : ℝ) * (if b = 0 then 1 else -1) =
        1 - 2 * if a ≠ b then 1 else 0 := by
      norm_num [Fin.forall_fin_two]
    have hsq := sq_nonneg (∑ x ∈ C, (if x i = 0 then 1 else -1 : ℝ))
    simp only [sq, sum_mul_sum, hsign, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
      mul_one] at hsq
    linarith
  -- Each codeword is at distance at least `d` from the others.
  have hlower : (C.card : ℝ) * ((C.card - 1) * d) ≤
      ∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ) := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x hx ↦ ?_
    have hcard : ((C.erase x).card : ℝ) = C.card - 1 :=
      eq_sub_of_add_eq (mod_cast card_erase_add_one hx)
    rw [← add_sum_erase C _ hx, hammingDist_self, Nat.cast_zero, zero_add, ← hcard, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun y hy ↦
      mod_cast hC x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm
  -- Summing over the coordinates bounds the sum of all distances from above.
  have hupper : 2 * ∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ) ≤ n * (C.card : ℝ) ^ 2 := by
    simp only [hammingDist, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    simp_rw [sum_comm (s := C) (t := univ), mul_sum (s := univ)]
    simpa using sum_le_card_nsmul univ _ _ fun i _ ↦ hcoord i
  have hpos : (0 : ℝ) < C.card := mod_cast hne.card_pos
  exact le_of_mul_le_mul_left (by linarith) hpos

end MathlibExt.Combinatorics.Coding.Plotkin
