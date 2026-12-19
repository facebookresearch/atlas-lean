/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.FibonacciIntegerFactorialCardPadicValRatFibDeltaEqOneLt

open MetaMathlibExt

-- Below the threshold, no denominator factor can contribute valuation one.
example {n p : ℕ} (hn : 37 ≤ n) (I J : Multiset ℕ)
    (hI : ∀ a ∈ I, 3 ≤ a ∧ a ≠ 6 ∧ a ≠ 12)
    (hJ : ∀ b ∈ J, 3 ≤ b ∧ b ≠ 6 ∧ b ≠ 12) (hd : ∀ a ∈ I, ∀ b ∈ J, a ≠ b)
    (hf : (n.factorial : ℚ) =
      (I.map fibCyclotomicValue).prod / (J.map fibCyclotomicValue).prod)
    (hp : p.Prime) (hz : 12 < fibEntryPoint p)
    (hsmall : 2 * (n : ℚ) ≤ fibEntryPoint p * p * ((p : ℚ) - 2)) :
    ∀ m ∈ J, padicValRat p (fibCyclotomicValue m / fibPrimitivePart m) ≠ 1 := by
  intro m hm he
  have h := card_padicValRat_fibDelta_eq_one_lt hn I J hI hJ hd hf hp hz
  have hpos : 0 < (fibEntryPoint p : ℚ) * p * ((p : ℚ) - 2) :=
    lt_of_lt_of_le (by positivity) hsmall
  have hlt := h.trans_le ((div_le_one₀ hpos).mpr hsmall)
  have hcard : (J.filter fun a =>
      padicValRat p (fibCyclotomicValue a / fibPrimitivePart a) = 1).card < 1 := by
    exact_mod_cast hlt
  have hzero := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hcard))
  have hmem : m ∈ J.filter fun a =>
      padicValRat p (fibCyclotomicValue a / fibPrimitivePart a) = 1 :=
    Multiset.mem_filter.mpr ⟨hm, he⟩
  rw [hzero] at hmem
  exact Multiset.notMem_zero _ hmem

-- A repeated contributing index uses its full multiplicity in the bound.
example {n p m : ℕ} (hn : 37 ≤ n) (I J : Multiset ℕ)
    (hI : ∀ a ∈ I, 3 ≤ a ∧ a ≠ 6 ∧ a ≠ 12)
    (hJ : ∀ b ∈ J, 3 ≤ b ∧ b ≠ 6 ∧ b ≠ 12) (hd : ∀ a ∈ I, ∀ b ∈ J, a ≠ b)
    (hf : (n.factorial : ℚ) =
      (I.map fibCyclotomicValue).prod / (J.map fibCyclotomicValue).prod)
    (hp : p.Prime) (hz : 12 < fibEntryPoint p)
    (he : padicValRat p (fibCyclotomicValue m / fibPrimitivePart m) = 1) :
    (J.count m : ℚ) < 2 * n / (fibEntryPoint p * p * ((p : ℚ) - 2)) := by
  apply lt_of_le_of_lt _ (card_padicValRat_fibDelta_eq_one_lt hn I J hI hJ hd hf hp hz)
  have h := Multiset.count_le_card m (J.filter fun a =>
    padicValRat p (fibCyclotomicValue a / fibPrimitivePart a) = 1)
  rw [Multiset.count_filter, ite_eq_left he] at h
  exact_mod_cast h
