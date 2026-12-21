/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Rat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# The arithmetic behind Hurwitz's bound `84 (g - 1)`

Let a finite group of order `n` act holomorphically and faithfully on a compact Riemann surface of
genus `g ≥ 2`, with
quotient of genus `h` and branch points with ramification indices `m i ≥ 2`. The Riemann–Hurwitz
formula reads `2 g - 2 = n (2 h - 2 + ∑ i, (1 - 1 / m i))`. This file proves the purely arithmetic
consequence `n ≤ 84 (g - 1)`, over `ℚ`, with no reference to Riemann surfaces.

## Main results

* `HurwitzAutomorphism.one_div_add_one_div_add_one_div_le`: for natural numbers `a, b, c` with
  `1 / a + 1 / b + 1 / c < 1` in `ℚ`, in fact `1 / a + 1 / b + 1 / c ≤ 41 / 42`.
* `HurwitzAutomorphism.two_add_one_div_forty_two_le_sum`: for integers `m i ≥ 2` indexed by a finite
  set `s`, if `R = ∑ i ∈ s, (1 - 1 / m i)` exceeds `2`, then `R ≥ 2 + 1 / 42`.
* `HurwitzAutomorphism.one_div_forty_two_le`: for a natural number `h`, if
  `2 h - 2 + ∑ i ∈ s, (1 - 1 / m i)` is positive, it is at least `1 / 42`.
* `HurwitzAutomorphism.le_eighty_four_mul`: if `g ≥ 2` and
  `2 g - 2 = n (2 h - 2 + ∑ i ∈ s, (1 - 1 / m i))` with natural numbers `n, g, h` and `m i ≥ 2`,
  then `n ≤ 84 (g - 1)`.

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter III, Lemma 3.8 (c) and the numerical part of the
  proof of Theorem 3.9 (Hurwitz's theorem).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

namespace HurwitzAutomorphism

/-- Reciprocals of positive natural numbers decrease: if `0 < x ≤ y`, then `1 / y ≤ 1 / x` in
`ℚ`. -/
private theorem one_div_le_one_div_nat {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    (1 / y : ℚ) ≤ 1 / x :=
  one_div_le_one_div_of_le (by exact_mod_cast hx) (by exact_mod_cast hxy)

/-- The sorted case of `one_div_add_one_div_add_one_div_le`. -/
private theorem one_div_add_one_div_add_one_div_le_of_le {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (h : (1 / a + 1 / b + 1 / c : ℚ) < 1) :
    (1 / a + 1 / b + 1 / c : ℚ) ≤ 41 / 42 := by
  have hb : 0 < b := ha.trans_le hab
  have hc : 0 < c := hb.trans_le hbc
  have hpos : ∀ x : ℕ, 0 < x → (0 : ℚ) < 1 / x := fun x hx ↦ by positivity
  -- `a ≥ 4`: every term is at most `1 / 4`.
  rcases le_or_gt 4 a with ha4 | ha4
  · have h1 := one_div_le_one_div_nat (by norm_num) ha4
    have h2 := one_div_le_one_div_nat (by norm_num) (ha4.trans hab)
    have h3 := one_div_le_one_div_nat (by norm_num) ((ha4.trans hab).trans hbc)
    push_cast at h1 h2 h3
    linarith
  interval_cases a
  · -- `a = 1`
    exfalso
    have := hpos b hb
    have := hpos c hc
    push_cast at h
    linarith
  · -- `a = 2`
    rcases le_or_gt 6 b with hb6 | hb6
    · have h2 := one_div_le_one_div_nat (by norm_num) hb6
      have h3 := one_div_le_one_div_nat (by norm_num) (hb6.trans hbc)
      push_cast at h2 h3 ⊢
      linarith
    interval_cases b
    · have := hpos c hc
      norm_num at h
      linarith
    · -- `b = 3`: `c ≥ 7`
      rcases le_or_gt 7 c with hc7 | hc7
      · have h3 := one_div_le_one_div_nat (by norm_num) hc7
        push_cast at h3 ⊢
        linarith
      · interval_cases c <;> norm_num at h
    · -- `b = 4`: `c ≥ 5`
      rcases le_or_gt 5 c with hc5 | hc5
      · have h3 := one_div_le_one_div_nat (by norm_num) hc5
        push_cast at h3 ⊢
        linarith
      · interval_cases c; norm_num at h
    · -- `b = 5`
      have h3 := one_div_le_one_div_nat (by norm_num) hbc
      push_cast at h3 ⊢
      linarith
  · -- `a = 3`
    rcases le_or_gt 4 b with hb4 | hb4
    · have h2 := one_div_le_one_div_nat (by norm_num) hb4
      have h3 := one_div_le_one_div_nat (by norm_num) (hb4.trans hbc)
      push_cast at h2 h3 ⊢
      linarith
    interval_cases b
    rcases le_or_gt 4 c with hc4 | hc4
    · have h3 := one_div_le_one_div_nat (by norm_num) hc4
      push_cast at h3 ⊢
      linarith
    · interval_cases c; norm_num at h

/-- If `1 / x + 1 / y < 1` for natural numbers `x, y` (with `1 / 0 = 0`), then
`1 / x + 1 / y ≤ 5 / 6`. -/
private theorem one_div_add_one_div_le {x y : ℕ} (h : (1 / x + 1 / y : ℚ) < 1) :
    (1 / x + 1 / y : ℚ) ≤ 5 / 6 := by
  wlog hxy : x ≤ y generalizing x y
  · have := this (by linarith) (le_of_not_ge hxy)
    linarith
  rcases le_or_gt 3 x with hx | hx
  · have h1 := one_div_le_one_div_nat (by norm_num) hx
    have h2 := one_div_le_one_div_nat (by norm_num) (hx.trans hxy)
    push_cast at h1 h2
    linarith
  interval_cases x
  · simp only [Nat.cast_zero, div_zero, zero_add] at h ⊢
    rcases Nat.lt_or_ge y 2 with hy | hy
    · interval_cases y <;> first | (norm_num at h; done) | norm_num
    · have := one_div_le_one_div_nat (by norm_num) hy
      push_cast at this
      linarith
  · have : (0 : ℚ) ≤ 1 / y := by positivity
    push_cast at h
    linarith
  · rcases Nat.lt_or_ge y 3 with hy | hy
    · interval_cases y
      norm_num at h
    · have := one_div_le_one_div_nat (by norm_num) hy
      push_cast at this ⊢
      linarith

/-- **The gap below `1`.** For natural numbers `a, b, c` with `1 / a + 1 / b + 1 / c < 1` in `ℚ`
(where `1 / 0 = 0`), in fact `1 / a + 1 / b + 1 / c ≤ 41 / 42`, with equality for `(2, 3, 7)`. -/
theorem one_div_add_one_div_add_one_div_le {a b c : ℕ} (h : (1 / a + 1 / b + 1 / c : ℚ) < 1) :
    (1 / a + 1 / b + 1 / c : ℚ) ≤ 41 / 42 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [Nat.cast_zero, div_zero, zero_add] at h ⊢
    have := one_div_add_one_div_le h
    linarith
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [Nat.cast_zero, div_zero, add_zero] at h ⊢
    have := one_div_add_one_div_le h
    linarith
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp only [Nat.cast_zero, div_zero, add_zero] at h ⊢
    have := one_div_add_one_div_le h
    linarith
  wlog hab : a ≤ b generalizing a b c
  · have := this (by linarith) hb ha hc (le_of_not_ge hab)
    linarith
  wlog hbc : b ≤ c generalizing a b c
  · rcases le_total a c with hac | hac
    · have := this (by linarith) ha hc hb hac (le_of_not_ge hbc)
      linarith
    · have := this (by linarith) hc ha hb hac hab
      linarith
  exact one_div_add_one_div_add_one_div_le_of_le ha hab hbc h

variable {ι : Type*} {s : Finset ι} {m : ι → ℕ}

/-- Each term `1 - 1 / r` with `r ≥ 2` is at least `1 / 2`. -/
private theorem one_half_le_one_sub {r : ℕ} (hr : 2 ≤ r) : (1 / 2 : ℚ) ≤ 1 - 1 / r := by
  have := one_div_le_one_div_nat (by norm_num) hr
  push_cast at this
  linarith

private theorem one_sub_lt_one {r : ℕ} (hr : 2 ≤ r) : (1 - 1 / r : ℚ) < 1 := by
  have : (0 : ℚ) < 1 / r := by
    have : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
    positivity
  linarith

/-- The terms `1 - 1 / m i` add up to at least half the number of terms. -/
private theorem card_div_two_le_sum (hm : ∀ i ∈ s, 2 ≤ m i) :
    (s.card / 2 : ℚ) ≤ ∑ i ∈ s, (1 - 1 / (m i : ℚ)) := by
  have h := Finset.card_nsmul_le_sum s (fun i ↦ (1 - 1 / (m i : ℚ))) (1 / 2)
    fun i hi ↦ one_half_le_one_sub (hm i hi)
  rw [nsmul_eq_mul] at h
  linarith

/-- The terms `1 - 1 / m i` add up to at most the number of terms. -/
private theorem sum_le_card (hm : ∀ i ∈ s, 2 ≤ m i) :
    ∑ i ∈ s, (1 - 1 / (m i : ℚ)) ≤ s.card := by
  have h := Finset.sum_le_card_nsmul s (fun i ↦ (1 - 1 / (m i : ℚ))) 1
    fun i hi ↦ (one_sub_lt_one (hm i hi)).le
  rw [nsmul_eq_mul, mul_one] at h
  exact h

/-- **A sum of terms `1 - 1 / m` above `2` exceeds it by at least `1 / 42`.** For integers
`m i ≥ 2` indexed by a finite set `s`, if `R = ∑ i ∈ s, (1 - 1 / m i)` is greater than `2`, then
`R ≥ 2 + 1 / 42`. -/
theorem two_add_one_div_forty_two_le_sum (hm : ∀ i ∈ s, 2 ≤ m i)
    (h : 2 < ∑ i ∈ s, (1 - 1 / (m i : ℚ))) : 2 + 1 / 42 ≤ ∑ i ∈ s, (1 - 1 / (m i : ℚ)) := by
  classical
  have hle := sum_le_card hm
  have hge := card_div_two_le_sum hm
  rcases le_or_gt 5 s.card with h5 | h5
  · have : (5 : ℚ) ≤ s.card := by exact_mod_cast h5
    linarith
  have h3 : 3 ≤ s.card := by
    by_contra h3
    have : (s.card : ℚ) ≤ 2 := by exact_mod_cast (by omega : s.card ≤ 2)
    linarith
  interval_cases hcard : s.card
  · -- three terms
    obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp hcard
    have hi := hm i (by simp)
    have hj := hm j (by simp)
    have hk := hm k (by simp)
    rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
      Finset.sum_singleton] at h ⊢
    have := one_div_add_one_div_add_one_div_le (a := m i) (b := m j) (c := m k) (by linarith)
    linarith
  · -- four terms: they are not all equal to `1 / 2`
    obtain ⟨i, hi⟩ : ∃ i ∈ s, 3 ≤ m i := by
      by_contra hall
      push Not at hall
      have heq : ∑ i ∈ s, (1 - 1 / (m i : ℚ)) = ∑ _i ∈ s, (1 / 2 : ℚ) := by
        refine Finset.sum_congr rfl fun i hi' ↦ ?_
        rw [show m i = 2 by have := hm i hi'; have := hall i hi'; omega]
        norm_num
      rw [heq, Finset.sum_const, hcard] at h
      norm_num at h
    rw [← Finset.add_sum_erase s _ hi.1]
    have hrest := card_div_two_le_sum (s := s.erase i) (m := m)
      fun j hj ↦ hm j (Finset.mem_of_mem_erase hj)
    rw [Finset.card_erase_of_mem hi.1, hcard] at hrest
    have := one_div_le_one_div_nat (by norm_num) hi.2
    push_cast at hrest this
    linarith

/-- **The Riemann–Hurwitz bracket is at least `1 / 42` when positive.** For a natural number `h`
and integers `m i ≥ 2` indexed by a finite set `s`, if
`B = 2 h - 2 + ∑ i ∈ s, (1 - 1 / m i)` is positive, then `B ≥ 1 / 42`. -/
theorem one_div_forty_two_le (hm : ∀ i ∈ s, 2 ≤ m i) {h : ℕ}
    (hB : 0 < (2 * h - 2 : ℚ) + ∑ i ∈ s, (1 - 1 / (m i : ℚ))) :
    1 / 42 ≤ (2 * h - 2 : ℚ) + ∑ i ∈ s, (1 - 1 / (m i : ℚ)) := by
  have hge := card_div_two_le_sum hm
  have hcard : (0 : ℚ) ≤ s.card := by positivity
  rcases Nat.lt_or_ge h 2 with h2 | h2
  · interval_cases h
    · -- `h = 0`
      have := two_add_one_div_forty_two_le_sum hm (by push_cast at hB ⊢; linarith)
      push_cast
      linarith
    · -- `h = 1`: there is a term, and it is at least `1 / 2`
      push_cast at hB ⊢
      obtain ⟨i, hi⟩ : s.Nonempty := by
        by_contra hs
        rw [Finset.not_nonempty_iff_eq_empty] at hs
        simp [hs] at hB
      have h1 : (1 : ℚ) ≤ s.card := by exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
      linarith
  · have : (2 : ℚ) ≤ h := by exact_mod_cast h2
    linarith

/-- **Hurwitz's bound, arithmetic form.** Let `n, g, h` be natural numbers with `g ≥ 2` and
`m i ≥ 2` integers indexed by a finite set `s`. If the Riemann–Hurwitz relation
`2 g - 2 = n (2 h - 2 + ∑ i ∈ s, (1 - 1 / m i))` holds in `ℚ`, then `n ≤ 84 (g - 1)`. -/
theorem le_eighty_four_mul (hm : ∀ i ∈ s, 2 ≤ m i) {n g h : ℕ} (hg : 2 ≤ g)
    (hRH : (2 * g - 2 : ℚ) = n * ((2 * h - 2 : ℚ) + ∑ i ∈ s, (1 - 1 / (m i : ℚ)))) :
    n ≤ 84 * (g - 1) := by
  set B := (2 * h - 2 : ℚ) + ∑ i ∈ s, (1 - 1 / (m i : ℚ))
  have hg' : (2 : ℚ) ≤ g := by exact_mod_cast hg
  have hn : (0 : ℚ) ≤ n := by positivity
  have hB : 0 < B := by
    by_contra hB
    push Not at hB
    nlinarith
  have hB42 := one_div_forty_two_le hm hB
  have hcast : ((84 * (g - 1) : ℕ) : ℚ) = 84 * ((g : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    norm_num
  have : (n : ℚ) ≤ 84 * ((g : ℚ) - 1) := by nlinarith
  exact_mod_cast hcast ▸ this

end HurwitzAutomorphism
