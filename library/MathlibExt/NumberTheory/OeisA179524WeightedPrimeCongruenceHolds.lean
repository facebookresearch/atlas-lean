/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
The statement and definitions are adapted from the Formal Conjectures file
`google-deepmind/formal-conjectures (`FormalConjectures/OEIS/179524.lean`, commit `62f56e8e4dab933a720f649721875c478b0ecf1c`)` under the license above.
The Meta notice covers the proof and integration changes.
-/

module

public import MathlibExt.NumberTheory.OeisA179524Defs

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A weighted prime congruence for OEIS A179524

For each odd prime `p`, the weighted sum of the first `p` terms of
[OEIS A179524](https://oeis.org/A179524) is congruent to `p(10(−1/p) + 7)` modulo `p²`.
Here the weight at index `j` is `20j + 17` and `(−1/p)` is the Legendre symbol.

## Main result

* `MathlibExt.NumberTheory.OeisA179524Wanted.weightedPrimeCongruence_holds` proves
  Zhi-Wei Sun's congruence.

## Proof

Write `p = 2h + 1` and group the double sum by the lower index `2n` of `C(j,2n)²`.
Telescoping in `j` changes the weight to `20n + 7`, with a correction from the last
column that gives the Legendre symbol term.

For the remaining sum, introduce a parameter `k` starting at zero. Telescoping in `n`
shows that each increment of `k` multiplies the sum by `(2k + 1)²`. At `k = h` all
interior terms vanish modulo `p²`. After cancelling the common product of odd squares,
the two endpoints contribute `3p` and `4p`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA179524Wanted

/-- Zhi-Wei Sun, July 1, 2010. Source clause 5: for every odd prime p, ∑_{k<p} (20k + 17) a(k) ≡
p(10(−1/p) + 7) (mod p²), with (−1/p) the Legendre symbol. -/
def weightedPrimeCongruence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_hp2 : p ≠ 2),
    (∑ k ∈ Finset.range p, ((20 * (k : ℤ) + 17) * a k)) ≡
      (p : ℤ) * (10 * legendreSym p (-1) + 7) [ZMOD (p : ℤ) ^ 2]

open Finset

private abbrev R (p : ℕ) := ZMod (p ^ 2)

private def col (p m : ℕ) : R p :=
  ∑ j ∈ range p, (j.choose m : R p) ^ 2

private def coeff (p n : ℕ) : R p :=
  (-4 : R p) ^ n * (n.centralBinom : R p) ^ 2

variable {p h : ℕ}

private lemma cast_prime (hp : p = 2 * h + 1) : (p : R p) = 2 * h + 1 := by
  simpa using congrArg (Nat.cast : ℕ → R p) hp

private lemma square_zero (p : ℕ) : (p : R p) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private lemma small_unit [hp : Fact p.Prime] {j : ℕ} (hj : 0 < j) (hlt : j < p) :
    IsUnit (j : R p) := by
  rw [ZMod.isUnit_iff_coprime]
  exact (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj hlt)).symm.pow_right 2

private lemma choose_step (p j m : ℕ) :
    ((j : R p) - m) * j.choose m = ((m : R p) + 1) * j.choose (m + 1) := by
  by_cases hm : m ≤ j
  · rw [mul_comm, mul_comm ((m : R p) + 1), ← Nat.cast_sub hm]
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      congrArg (Nat.cast : ℕ → R p) (Nat.choose_succ_right_eq j m).symm
  · simp [Nat.choose_eq_zero_of_lt (show j < m by omega),
      Nat.choose_eq_zero_of_lt (show j < m + 1 by omega)]

-- This boundary term vanishes at both ends of the summation interval.
private def boundary (p m j : ℕ) : R p := (((j : R p) - m) * j.choose m) ^ 2

private lemma boundary_succ (p m j : ℕ) :
    boundary p m (j + 1) = (((j : R p) + 1) * j.choose m) ^ 2 := by
  unfold boundary
  rw [choose_step]
  congr 1
  rw [mul_comm ((m : R p) + 1)]
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
    congrArg (Nat.cast : ℕ → R p) (Nat.add_one_mul_choose_eq j m).symm

private lemma telescope (p m : ℕ) (f : ℕ → R p) :
    ∑ j ∈ range p, (f (j + 1) * boundary p m (j + 1) - f j * boundary p m j) = 0 := by
  rw [sum_range_sub (fun j => f j * boundary p m j)]
  have h0 : boundary p m 0 = 0 := by
    cases m <;> simp [boundary]
  have hp : boundary p m p = 0 := by
    cases p with
    | zero => exact h0
    | succ q =>
      rw [boundary_succ, ← Nat.cast_succ, mul_pow, square_zero, zero_mul]
  rw [h0, hp, mul_zero, mul_zero, sub_zero]

private lemma col_step [Fact p.Prime] {m : ℕ} (hm : m + 1 < p) :
    2 * (2 * (m : R p) + 3) * col p (m + 1) = (m + 1 : R p) * col p m := by
  have hu : IsUnit ((m : R p) + 1) := by
    simpa using small_unit (Nat.succ_pos m) hm
  apply (hu.pow 2).mul_left_cancel
  apply sub_eq_zero.mp
  rw [← telescope p m (fun j => 2 * j - 3 * (m + 1 : R p))]
  unfold col
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [boundary_succ, boundary, Nat.cast_succ]
  linear_combination 2 * (2 * (m : R p) + 3) *
    (congrArg (fun x : R p => x ^ 2) (choose_step p j m).symm)

private lemma weighted_col [Fact p.Prime] {n : ℕ} (hn : 2 * n + 1 < p) :
    ∑ j ∈ range p, (20 * (j : R p) + 17) * (j.choose (2 * n) : R p) ^ 2 =
      (20 * (n : R p) + 7) * col p (2 * n) := by
  have hu : IsUnit (2 * (n : R p) + 1) := by
    simpa using small_unit (Nat.succ_pos (2 * n)) hn
  apply hu.mul_left_cancel
  apply sub_eq_zero.mp
  rw [← telescope p (2 * n) (fun _ => 10)]
  unfold col
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [boundary_succ, boundary]
  push_cast
  ring

private lemma col_last (hp : p = 2 * h + 1) : col p (2 * h) = 1 := by
  unfold col
  rw [sum_eq_single (2 * h)]
  · simp
  · intro j hj hne
    simp [Nat.choose_eq_zero_of_lt (show j < 2 * h by
      have := mem_range.mp hj
      omega)]
  · simp [hp]

private lemma expand_a (hp : p = 2 * h + 1) {j : ℕ} (hj : j < p) :
    (a j : R p) = ∑ n ∈ range (h + 1), coeff p n * (j.choose (2 * n) : R p) ^ 2 := by
  unfold a
  push_cast
  let f (n : ℕ) := coeff p n * (j.choose (2 * n) : R p) ^ 2
  have trunc (r : ℕ) (hr : r ≤ p) (hl : j < 2 * r) :
      ∑ n ∈ range r, f n = ∑ n ∈ range p, f n := by
    refine sum_subset (range_mono hr) fun n _ hn => ?_
    simp only [mem_range] at hn
    simp [f, Nat.choose_eq_zero_of_lt (show j < 2 * n by omega)]
  refine (sum_congr (s₁ := range (j + 1)) (f := _) (g := f) rfl ?_).trans
    ((trunc (j + 1) hj (by omega)).trans (trunc (h + 1) (by omega) (by omega)).symm)
  intro n _
  have e := Nat.choose_mul (n := j) (k := 2 * n) (s := n) (by omega)
  rw [show 2 * n - n = n by omega] at e
  have e' := congrArg (Nat.cast : ℕ → R p) e
  simp only [Nat.cast_mul] at e'
  unfold f coeff
  rw [Nat.centralBinom_eq_two_mul_choose, mul_assoc, ← mul_pow, ← e']
  ring

private lemma rearrange [Fact p.Prime] (hp : p = 2 * h + 1) :
    ∑ j ∈ range p, (20 * (j : R p) + 17) * (a j : R p) =
      (∑ n ∈ range (h + 1), (20 * (n : R p) + 7) * (coeff p n * col p (2 * n))) +
        10 * p * coeff p h := by
  let w (n : ℕ) := ∑ j ∈ range p, (20 * (j : R p) + 17) * (j.choose (2 * n) : R p) ^ 2
  have hw : w h = 20 * (2 * (h : R p)) + 17 := by
    unfold w
    rw [sum_eq_single (2 * h)]
    · simp
    · intro j hj hne
      have := mem_range.mp hj
      simp [Nat.choose_eq_zero_of_lt (show j < 2 * h by omega)]
    · simp [hp]
  trans ∑ n ∈ range (h + 1), coeff p n * w n
  · unfold w
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [expand_a hp (mem_range.mp hj), mul_sum]
    exact sum_congr rfl fun n _ => mul_left_comm _ _ _
  rw [sum_range_succ, sum_range_succ, add_assoc]
  congr 1
  · refine sum_congr rfl fun n hn => ?_
    have := mem_range.mp hn
    unfold w
    rw [weighted_col (by omega : 2 * n + 1 < p)]
    ring
  · rw [hw, col_last hp, cast_prime hp]
    ring

private lemma coeff_step (p n : ℕ) :
    ((n : R p) + 1) ^ 2 * coeff p (n + 1) = -16 * (2 * n + 1 : R p) ^ 2 * coeff p n := by
  have e := congrArg (Nat.cast : ℕ → R p) (Nat.succ_mul_centralBinom_succ n)
  push_cast at e
  unfold coeff
  rw [pow_succ (-4 : R p) n, mul_left_comm, ← mul_pow, e]
  ring

private lemma double_step [Fact p.Prime] {n : ℕ} (hn : 2 * n + 2 < p) :
    4 * (4 * n + 3 : R p) * (4 * n + 5) * col p (2 * n + 2) =
      2 * (n + 1 : R p) * (2 * n + 1) * col p (2 * n) := by
  have e := col_step (p := p) (m := 2 * n) (by omega)
  have f := col_step (p := p) (m := 2 * n + 1) hn
  push_cast at e f
  linear_combination 2 * ((n : R p) + 1) * e + 2 * (4 * (n : R p) + 3) * f

-- The two products shift the numerator and denominator factors of the recurrence.
private def rising (p n k : ℕ) : R p :=
  ∏ i ∈ range k, (2 * (n : R p) + 2 * i + 1)

private def falling (p n k : ℕ) : R p :=
  ∏ i ∈ range k, (2 * (i : R p) - 4 * n - 1)

private def term (p n k : ℕ) : R p :=
  coeff p n * col p (2 * n) * rising p n k * falling p n k

private lemma term_succ (p n k : ℕ) :
    term p n (k + 1) =
      (2 * (n : R p) + 2 * k + 1) * (2 * k - 4 * n - 1) * term p n k := by
  unfold term rising falling
  rw [prod_range_succ, prod_range_succ]
  ring

private lemma adjacent [Fact p.Prime] {n : ℕ} (hn : 2 * n + 2 < p) (k : ℕ) :
    ((n : R p) + 1) * (4 * n - 2 * k + 3) * (4 * n - 2 * k + 5) * term p (n + 1) k =
      -8 * (2 * n + 1 : R p) ^ 2 * (2 * n + 2 * k + 1) * term p n k := by
  induction k with
  | zero =>
    have ht : IsUnit (2 : R p) := by
      simpa using small_unit (j := 2) (by decide) (by omega : 2 < p)
    have hu : IsUnit ((n : R p) + 1) := by
      simpa using small_unit (Nat.succ_pos n) (by omega : n + 1 < p)
    apply ((ht.pow 2).mul hu).mul_left_cancel
    simp only [term, rising, falling, range_zero, prod_empty, mul_one, Nat.cast_zero,
      mul_zero, sub_zero, add_zero, Nat.mul_add]
    calc
      _ = (((n : R p) + 1) ^ 2 * coeff p (n + 1)) *
          (4 * (4 * n + 3) * (4 * n + 5) * col p (2 * n + 2)) := by ring
      _ = _ := by
        rw [coeff_step, double_step hn]
        ring
  | succ k ih =>
    rw [term_succ, term_succ]
    push_cast
    linear_combination (2 * (n : R p) + 2 * k + 3) * (2 * k - 4 * n - 1) * ih

private def weight (p n k : ℕ) : R p :=
  (20 * (n : R p) + 2 * k + 7) * term p n k

-- The difference between successive values of this expression telescopes in n.
private def flux (p n k : ℕ) : R p :=
  2 * (n : R p) * (4 * n - 2 * k - 1) * (4 * n - 2 * k + 1) * term p n k

private lemma flux_succ [Fact p.Prime] (hp : p = 2 * h + 1) {n : ℕ} (hn : n ≤ h) (k : ℕ) :
    flux p (n + 1) k =
      -16 * (2 * n + 1 : R p) ^ 2 * (2 * n + 2 * k + 1) * term p n k := by
  unfold flux
  rcases hn.eq_or_lt with rfl | hn
  · have hz : col p (2 * (n + 1)) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have := mem_range.mp hj
      simp [Nat.choose_eq_zero_of_lt (show j < 2 * (n + 1) by omega)]
    rw [← cast_prime hp, square_zero]
    simp [term, hz]
  · push_cast
    linear_combination 2 * adjacent (p := p) (n := n) (by omega) k

private lemma shift [Fact p.Prime] (hp : p = 2 * h + 1) (k : ℕ) :
    ∑ n ∈ range (h + 1), weight p n (k + 1) =
      (2 * (k : R p) + 1) ^ 2 * ∑ n ∈ range (h + 1), weight p n k := by
  apply sub_eq_zero.mp
  rw [mul_sum, ← sum_sub_distrib]
  trans ∑ n ∈ range (h + 1), (flux p (n + 1) k - flux p n k)
  · refine sum_congr rfl fun n hn => ?_
    rw [flux_succ hp (Nat.le_of_lt_succ (mem_range.mp hn))]
    unfold weight flux
    rw [term_succ, Nat.cast_succ]
    ring
  rw [sum_range_sub (fun n => flux p n k), flux_succ hp le_rfl, ← cast_prime hp, square_zero]
  simp [flux]

private def scale (p k : ℕ) : R p := (∏ i ∈ range k, (2 * (i : R p) + 1)) ^ 2

private lemma iterate_shift [Fact p.Prime] (hp : p = 2 * h + 1) (k : ℕ) :
    ∑ n ∈ range (h + 1), weight p n k =
      scale p k * ∑ n ∈ range (h + 1), weight p n 0 := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    rw [shift hp, ih]
    unfold scale
    rw [prod_range_succ, mul_pow]
    ring

private lemma scale_unit [Fact p.Prime] (hp : p = 2 * h + 1) :
    IsUnit (scale p h) := by
  apply IsUnit.pow
  apply IsUnit.prod_iff.mpr
  intro i hi
  have := mem_range.mp hi
  simpa using small_unit (Nat.succ_pos (2 * i)) (by omega : 2 * i + 1 < p)

private lemma col_zero (p : ℕ) : col p 0 = p := by simp [col]

private lemma first_term (hp : p = 2 * h + 1) :
    weight p 0 h = 3 * p * scale p h := by
  have he (k : ℕ) : (2 * (k : R p) - 1) * term p 0 k = -(p : R p) * scale p k := by
    induction k with
    | zero => simp [term, coeff, col_zero, rising, falling, scale]
    | succ k ih =>
      rw [term_succ]
      unfold scale at *
      rw [prod_range_succ]
      push_cast
      linear_combination (2 * (k : R p) + 1) ^ 2 * ih
  have hz : (p : R p) * term p 0 h = 0 := by
    unfold term
    rw [Nat.mul_zero, col_zero]
    linear_combination coeff p 0 * rising p 0 h * falling p 0 h * square_zero p
  rw [cast_prime hp] at hz
  unfold weight
  rw [Nat.cast_zero]
  linear_combination 4 * hz - 3 * he h

private def reduce (p : ℕ) : R p →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

private lemma multiple [Fact p.Prime] {x : R p} (hx : reduce p x = 0) : (p : R p) ∣ x := by
  have he : (x.val : ZMod p) = 0 := by
    rw [← map_natCast (reduce p), ZMod.natCast_zmod_val, hx]
  obtain ⟨a, ha⟩ := (ZMod.natCast_eq_zero_iff _ _).mp he
  exact ⟨a, by rw [← Nat.cast_mul, ← ha, ZMod.natCast_zmod_val]⟩

private lemma lift_eq [Fact p.Prime] {x y : R p} (he : reduce p x = reduce p y) :
    (p : R p) * x = p * y := by
  obtain ⟨a, ha⟩ := multiple (x := x - y) (by rw [map_sub, he, sub_self])
  apply sub_eq_zero.mp
  rw [← mul_sub, ha, ← mul_assoc, ← sq, square_zero, zero_mul]

private lemma col_small [Fact p.Prime] (hp : p = 2 * h + 1) {m : ℕ} (hm : m < h) :
    reduce p (col p m) = 0 := by
  induction m with
  | zero => rw [col_zero, map_natCast, ZMod.natCast_self]
  | succ m ih =>
    have e := congrArg (reduce p) (col_step (p := p) (m := m) (by omega))
    simp only [map_mul, ih (by omega), mul_zero] at e
    have ht : IsUnit (2 : R p) := by
      simpa using small_unit (j := 2) (by decide) (by omega : 2 < p)
    have hu : IsUnit (2 * (m : R p) + 3) := by
      simpa using small_unit (j := 2 * m + 3) (by omega) (by omega : 2 * m + 3 < p)
    apply ((ht.map (reduce p)).mul (hu.map (reduce p))).mul_left_cancel
    rwa [mul_zero]

private lemma prime_relation (hp : p = 2 * h + 1) : 2 * (h : ZMod p) + 1 = 0 := by
  simpa using (congrArg (Nat.cast : ℕ → ZMod p) hp).symm

-- The first product supplies a factor of p. The second comes from the column
-- for small indices and from the other product for large indices.
private lemma interior [Fact p.Prime] (hp : p = 2 * h + 1) {n : ℕ}
    (hn : 0 < n) (hlt : n < h) : weight p n h = 0 := by
  have hr : reduce p (rising p n h) = 0 := by
    unfold rising
    rw [map_prod]
    apply prod_eq_zero (mem_range.mpr (show h - n < h by omega))
    simp only [map_add, map_mul, map_natCast, map_ofNat, map_one, Nat.cast_sub hlt.le,
      map_sub]
    linear_combination prime_relation hp
  have hz : reduce p (col p (2 * n) * falling p n h) = 0 := by
    rw [map_mul]
    by_cases hn' : 2 * n < h
    · rw [col_small hp hn', zero_mul]
    have hf : reduce p (falling p n h) = 0 := by
      unfold falling
      rw [map_prod]
      apply prod_eq_zero (mem_range.mpr (show 2 * n - h < h by omega))
      simp only [map_sub, map_mul, map_natCast, map_ofNat, map_one,
        Nat.cast_sub (le_of_not_gt hn'), Nat.cast_mul, Nat.cast_ofNat]
      linear_combination -prime_relation hp
    rw [hf, mul_zero]
  obtain ⟨a, ha⟩ := multiple hr
  have he := lift_eq (x := col p (2 * n) * falling p n h) (y := 0) (by rw [hz, map_zero])
  unfold weight term
  rw [ha]
  linear_combination (20 * (n : R p) + 2 * h + 7) * coeff p n * a * he

private lemma central_sign [Fact p.Prime] (hp : p = 2 * h + 1) :
    (h.centralBinom : ZMod p) = (-1) ^ h := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  suffices ∀ m ≤ 2 * h, ((2 * h).choose m : ZMod p) = (-1) ^ m from this h (by omega)
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hu : IsUnit ((m : ZMod p) + 1) := by
      simpa using (small_unit (Nat.succ_pos m) (by omega : m + 1 < p)).map (reduce p)
    apply hu.mul_left_cancel
    have he := congrArg (reduce p) (choose_step p (2 * h) m)
    simp only [map_mul, map_sub, map_add, map_natCast, map_one, Nat.cast_mul, Nat.cast_ofNat,
      map_ofNat, ih (by omega)] at he
    rw [← he, pow_succ (-1 : ZMod p)]
    linear_combination (-1 : ZMod p) ^ m * prime_relation hp

private lemma coeff_sign [Fact p.Prime] (hp : p = 2 * h + 1) (hh : 0 < h) :
    reduce p (coeff p h) = (-1) ^ h := by
  have hu : IsUnit (2 : ZMod p) := by
    simpa [map_ofNat] using (small_unit (j := 2) (by decide) (by omega : 2 < p)).map (reduce p)
  have hf := ZMod.pow_card_sub_one_eq_one hu.ne_zero
  rw [show p - 1 = 2 * h by omega, pow_mul] at hf
  unfold coeff
  rw [map_mul, map_pow, map_pow, map_natCast, central_sign hp, map_neg, map_ofNat,
    show (-4 : ZMod p) = -1 * 2 ^ 2 by ring, mul_pow, hf, mul_one,
    ← pow_mul, Nat.mul_comm h 2, pow_mul]
  simp

private def odds (p h : ℕ) : ZMod p := ∏ i ∈ range h, (2 * (i : ZMod p) + 1)

private lemma falling_last (hp : p = 2 * h + 1) :
    reduce p (falling p h h) = odds p h := by
  unfold falling odds
  rw [map_prod]
  refine prod_congr rfl fun i _ => ?_
  simp only [map_sub, map_mul, map_natCast, map_ofNat, map_one]
  linear_combination -2 * prime_relation hp

private def tail (p s : ℕ) : R p :=
  ∏ i ∈ range s, (2 * ((s + 1 : ℕ) : R p) + 2 * ((i + 1 : ℕ) : R p) + 1)

private lemma rising_last {s : ℕ} (hp : p = 2 * (s + 1) + 1) :
    rising p (s + 1) (s + 1) = p * tail p s := by
  unfold rising
  rw [prod_range_succ', cast_prime hp]
  rw [Nat.cast_zero, mul_zero, add_zero, mul_comm]
  rfl

-- Reverse the even factors left after extracting p. Modulo p they are the
-- negatives of the odd factors from 3 through p - 2.
private lemma tail_sign {s : ℕ} (hp : p = 2 * (s + 1) + 1) :
    reduce p (tail p s) = (-1) ^ s * odds p (s + 1) := by
  unfold tail odds
  rw [map_prod, prod_range_succ' (fun i => 2 * (i : ZMod p) + 1)]
  simp only [Nat.cast_zero, mul_zero, zero_add, mul_one]
  have hc : (-1 : ZMod p) ^ s = ∏ _i ∈ range s, (-1 : ZMod p) := by simp
  rw [← prod_range_reflect (fun i => 2 * ((i + 1 : ℕ) : ZMod p) + 1) s,
    hc, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [show s - 1 - i + 1 = s - i by omega, Nat.cast_sub (by omega : i ≤ s)]
  simp only [map_add, map_mul, map_natCast, map_ofNat, map_one, Nat.cast_add, Nat.cast_one]
  have he := prime_relation hp
  push_cast at he
  linear_combination 2 * he

private lemma last_term [Fact p.Prime] (hp : p = 2 * h + 1) (hh : 0 < h) :
    weight p h h = 4 * p * scale p h := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  unfold weight term
  rw [col_last hp, rising_last hp, mul_one]
  let a := 20 * ((s + 1 : ℕ) : R p) + 2 * ((s + 1 : ℕ) : R p) + 7
  trans (p : R p) * (a * coeff p (s + 1) * tail p s * falling p (s + 1) (s + 1))
  · unfold a
    ring
  rw [mul_comm (4 : R p), mul_assoc (p : R p) 4]
  apply lift_eq
  have ha : reduce p a = -4 := by
    unfold a
    simp only [map_add, map_mul, map_natCast, map_ofNat]
    linear_combination 11 * prime_relation hp
  have hs : reduce p (scale p (s + 1)) = odds p (s + 1) ^ 2 := by
    simp only [scale, odds, map_pow, map_prod, map_add, map_mul, map_natCast, map_ofNat, map_one]
  rw [map_mul, map_mul, map_mul, ha, coeff_sign hp hh, tail_sign hp, falling_last hp,
    map_mul, map_ofNat, hs, pow_succ (-1 : ZMod p) s]
  have he : ((-1 : ZMod p) ^ s) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm s 2, pow_mul]
    simp
  linear_combination 4 * odds p (s + 1) ^ 2 * he

private lemma sum_weight [Fact p.Prime] (hp : p = 2 * h + 1) (hh : 0 < h) :
    ∑ n ∈ range (h + 1), (20 * (n : R p) + 7) * (coeff p n * col p (2 * n)) = 7 * p := by
  have he : ∑ n ∈ range h, weight p n h = weight p 0 h := by
    refine sum_eq_single 0 (fun n hn hn0 => ?_) (by simp [hh])
    exact interior hp (Nat.pos_of_ne_zero hn0) (mem_range.mp hn)
  have hs := iterate_shift hp h
  rw [sum_range_succ, he, first_term hp, last_term hp hh] at hs
  apply (scale_unit hp).mul_left_cancel
  have hw : ∀ n, weight p n 0 = (20 * (n : R p) + 7) * (coeff p n * col p (2 * n)) := by
    intro n
    simp [weight, term, rising, falling]
  simp only [hw] at hs
  linear_combination -hs

/-- Zhi-Wei Sun, July 1, 2010. Source clause 5: for every odd prime p, ∑_{k<p} (20k + 17) a(k) ≡
p(10(−1/p) + 7) (mod p²), with (−1/p) the Legendre symbol.

Moved from `OpenConjectures/NumberTheory/OeisA179524`. -/
public theorem weightedPrimeCongruence_holds : weightedPrimeCongruence
    := by
  intro p hprime hp2
  obtain ⟨h, hp⟩ := hprime.out.odd_of_ne_two hp2
  have hh : 0 < h := by
    have := hprime.out.two_le
    omega
  have hs : (p : R p) * coeff p h = p * (legendreSym p (-1) : R p) := by
    apply lift_eq
    rw [coeff_sign hp hh, map_intCast, legendreSym.eq_pow, show p / 2 = h by omega]
    simp
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [rearrange hp, sum_weight hp hh]
  linear_combination 10 * hs

end MathlibExt.NumberTheory.OeisA179524Wanted
