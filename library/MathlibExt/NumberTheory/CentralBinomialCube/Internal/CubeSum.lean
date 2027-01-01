/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.CentralBinomialCube.Internal.LegendreLift
import MathlibExt.NumberTheory.WilsonFermatQuotient
import Mathlib.Data.Nat.Choose.Lucas
import MathlibExt.RingTheory.Polynomial.ShiftedLegendreSquare

/-!
# Sums of cubes of central binomial coefficients modulo `p³`

Let `p = 2m + 1` be a prime and `M = pm + m`. Modulo `p³`, the sum of `C(2k, k)³` over
`k ≤ p(p - 1)` agrees with `∑_{k ≤ M} cₖ C(2k, k) 16^k`, where `cₖ` is the `k`th coefficient of
the shifted Legendre polynomial of degree `M`, provided the latter sum vanishes modulo `p`.
-/

namespace MathlibExt.NumberTheory.CentralBinomialCubeInternal

open Polynomial Finset

variable {p m : ℕ} [Fact p.Prime]

-- The odd number `2i + 1` squared, with a factor `p²` removed when `p` divides it.
private def oddSq (p i : ℕ) : ℕ := if p ∣ 2 * i + 1 then ((2 * i + 1) / p) ^ 2 else (2 * i + 1) ^ 2

-- `(2i + 1)² - p⁴`, with the same factor removed.
private def oddSqSub (p i : ℕ) : ℤ :=
  if p ∣ 2 * i + 1 then (((2 * i + 1) / p) ^ 2 : ℕ) - (p : ℤ) ^ 2
  else (((2 * i + 1) ^ 2 : ℕ) : ℤ) - (p : ℤ) ^ 4

private lemma oddSq_mul (i : ℕ) :
    (oddSq p i : ℤ) * (((2 * i + 1 : ℕ) : ℤ) ^ 2 - (p : ℤ) ^ 4) =
      oddSqSub p i * ((2 * i + 1 : ℕ) : ℤ) ^ 2 := by
  unfold oddSq oddSqSub
  split_ifs with hd
  · obtain ⟨q, hq⟩ := hd
    rw [hq, Nat.mul_div_cancel_left q (Fact.out : p.Prime).pos]
    push_cast; ring
  · push_cast; ring

-- The coefficients of the shifted Legendre polynomial of degree `M = pm + m` against the squared
-- central binomial coefficients, as an exact identity.
private lemma prod_identity (h : 2 * m + 1 = p) (k : ℕ) :
    (∏ i ∈ range k, (oddSq p i : ℤ)) * ((shiftedLegendre (p * m + m)).coeff k * 16 ^ k) =
      (∏ i ∈ range k, oddSqSub p i) * (k.centralBinom : ℤ) ^ 2 := by
  induction k with
  | zero => simp [coeff_shiftedLegendre]
  | succ k ih =>
    have hs := Polynomial.LegendreSquare.coeff_step (p * m + m) k
    have hc := congrArg (Nat.cast : ℕ → ℤ) (Nat.succ_mul_centralBinom_succ k)
    have hc2 : (((k + 1 : ℕ) : ℤ) * ((k + 1).centralBinom : ℤ)) ^ 2 =
        (2 * (2 * (k : ℤ) + 1) * (k.centralBinom : ℤ)) ^ 2 := by
      push_cast at hc ⊢; rw [hc]
    have hab := oddSq_mul (p := p) k
    have hp : (2 * (m : ℤ) + 1) = p := by exact_mod_cast h
    have hM : 4 * (((p * m + m : ℕ) : ℤ) * (((p * m + m : ℕ) : ℤ) + 1)) = (p : ℤ) ^ 4 - 1 := by
      push_cast
      linear_combination (1 + (p : ℤ)) * (2 * p * m + 2 * m + 1 + (p : ℤ) ^ 2) * hp
    apply mul_right_cancel₀ (by positivity : ((k : ℤ) + 1) ^ 2 ≠ 0)
    rw [prod_range_succ, prod_range_succ]
    set Ak := ∏ i ∈ range k, (oddSq p i : ℤ)
    set Bk := ∏ i ∈ range k, oddSqSub p i
    set c := (shiftedLegendre (p * m + m)).coeff k
    push_cast at hs hab hM hc2 ⊢
    linear_combination Ak * (oddSq p k : ℤ) * 16 ^ (k + 1) * hs +
      4 * Ak * 16 ^ k * c * hab + 4 * oddSqSub p k * (2 * (k : ℤ) + 1) ^ 2 * ih -
      4 * Ak * (oddSq p k : ℤ) * 16 ^ k * c * hM - Bk * oddSqSub p k * hc2

-- The weight `γₖ = ∑_{i<k, p ∣ 2i+1} (((2i+1)/p)²)⁻¹` in `ZMod (p³)`, the quotient taken in `ℕ`
-- and `⁻¹` the inverse of `ZMod (p³)`.
private def cubeWeight (p k : ℕ) : ZMod (p ^ 3) :=
  ∑ i ∈ range k, if p ∣ 2 * i + 1 then ((oddSq p i : ℕ) : ZMod (p ^ 3))⁻¹ else 0

private lemma oddSq_coprime {i : ℕ} (hi : 2 * i + 1 < p ^ 2) : Nat.Coprime (oddSq p i) p := by
  have hpp := (Fact.out : p.Prime)
  unfold oddSq
  split_ifs with hd
  · obtain ⟨q, hq⟩ := hd
    rw [hq, Nat.mul_div_cancel_left q hpp.pos]
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    have hqp : q < p := by
      by_contra hc
      push Not at hc
      have h1 : p * p ≤ p * q := Nat.mul_le_mul_left p hc
      rw [← hq, ← sq] at h1
      omega
    exact ((Nat.coprime_of_lt_prime hq0 hqp hpp).symm).pow_left 2
  · exact Nat.Coprime.pow_left 2 (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hd))

private lemma odd_lt_sq (h : 2 * m + 1 = p) {i k : ℕ} (hi : i < k) (hk : k ≤ p * m + m) :
    2 * i + 1 < p ^ 2 := by
  subst h
  nlinarith

-- For a prime `p = 2m + 1` and `k ≤ M = pm + m`, modulo `p³` the `k`th coefficient of the shifted
-- Legendre polynomial of degree `M` times `16^k` is `C(2k, k)² (1 - p² γₖ)`.
private lemma coeff_cube_modEq (h : 2 * m + 1 = p) {k : ℕ} (hk : k ≤ p * m + m) :
    (((shiftedLegendre (p * m + m)).coeff k * 16 ^ k : ℤ) : ZMod (p ^ 3)) =
      ((k.centralBinom : ℤ) : ZMod (p ^ 3)) ^ 2 *
        (1 - (p : ZMod (p ^ 3)) ^ 2 * cubeWeight p k) := by
  have hp3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hp4 : ((p : ZMod (p ^ 3)) ^ 2) ^ 2 = 0 := by
    linear_combination (p : ZMod (p ^ 3)) * hp3
  have hid := congrArg (Int.cast : ℤ → ZMod (p ^ 3)) (prod_identity h k)
  simp only [Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat] at hid
  have hb (i : ℕ) : ((oddSqSub p i : ℤ) : ZMod (p ^ 3)) =
      (oddSq p i : ZMod (p ^ 3)) + (p : ZMod (p ^ 3)) ^ 2 * -(if p ∣ 2 * i + 1 then 1 else 0) := by
    unfold oddSqSub oddSq
    split_ifs with hd
    · simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast]; ring
    · simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast]
      linear_combination -(p : ZMod (p ^ 3)) * hp3
  have hunit : ∀ i < k, (oddSq p i : ZMod (p ^ 3)) * (oddSq p i : ZMod (p ^ 3))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one _ ((oddSq_coprime (odd_lt_sq h hi hk)).pow_right 3)
  have hprod : ∏ i ∈ range k, ((oddSqSub p i : ℤ) : ZMod (p ^ 3)) =
      (∏ i ∈ range k, (oddSq p i : ZMod (p ^ 3))) * (1 + (p : ZMod (p ^ 3)) ^ 2 *
        ∑ i ∈ range k, -(if p ∣ 2 * i + 1 then (1 : ZMod (p ^ 3)) else 0) *
          (oddSq p i : ZMod (p ^ 3))⁻¹) := by
    rw [← WilsonFaulhaberWanted.prod_one_add_mul_of_square_zero _ (by rw [← sq]; exact hp4),
      ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    rw [hb i]
    linear_combination (-((p : ZMod (p ^ 3)) ^ 2 * -(if p ∣ 2 * i + 1 then (1 : ZMod (p ^ 3))
      else 0))) * hunit i (mem_range.mp hi)
  rw [hprod] at hid
  have hPQ : (∏ i ∈ range k, (oddSq p i : ZMod (p ^ 3))) *
      ∏ i ∈ range k, (oddSq p i : ZMod (p ^ 3))⁻¹ = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun i hi => hunit i (mem_range.mp hi)
  have hS : (∑ i ∈ range k, -(if p ∣ 2 * i + 1 then (1 : ZMod (p ^ 3)) else 0) *
      (oddSq p i : ZMod (p ^ 3))⁻¹) = -cubeWeight p k := by
    rw [cubeWeight, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [hS] at hid
  push_cast
  set P := ∏ i ∈ range k, (oddSq p i : ZMod (p ^ 3))
  set Q := ∏ i ∈ range k, (oddSq p i : ZMod (p ^ 3))⁻¹
  linear_combination Q * hid - (((shiftedLegendre (p * m + m)).coeff k : ZMod (p ^ 3)) * 16 ^ k -
    (1 + (p : ZMod (p ^ 3)) ^ 2 * -cubeWeight p k) * ((k.centralBinom : ZMod (p ^ 3))) ^ 2) * hPQ

/-! ### Digits modulo `p` -/

private lemma centralBinom_digit (h : 2 * m + 1 = p) (j : ℕ) {r : ℕ} (hr : r ≤ m) :
    ((p * j + r).centralBinom : ZMod p) =
      (j.centralBinom : ZMod p) * (r.centralBinom : ZMod p) := by
  have hp : 0 < p := by omega
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p * (2 * j) + 2 * r)
    (k := p * j + r)
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 * r < p),
    Nat.mod_eq_of_lt (by omega : r < p), Nat.mul_add_div hp, Nat.mul_add_div hp,
    Nat.div_eq_of_lt (by omega : 2 * r < p), Nat.div_eq_of_lt (by omega : r < p), add_zero,
    add_zero] at hl
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    Nat.centralBinom_eq_two_mul_choose, show 2 * (p * j + r) = p * (2 * j) + 2 * r by ring]
  have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hl
  rw [Nat.cast_mul] at hz
  rw [hz, mul_comm]

private lemma centralBinom_carry (h : 2 * m + 1 = p) (j : ℕ) {r : ℕ} (hr : m < r) (hrp : r < p) :
    ((p * j + r).centralBinom : ZMod p) = 0 := by
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
    (n := p * (2 * j + 1) + (2 * r - p)) (k := p * j + r)
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 * r - p < p),
    Nat.mod_eq_of_lt hrp, Nat.choose_eq_zero_of_lt (by omega : 2 * r - p < r), zero_mul] at hl
  rw [Nat.centralBinom_eq_two_mul_choose,
    show 2 * (p * j + r) = p * (2 * j + 1) + (2 * r - p) by
      have e : p * (2 * j + 1) = 2 * (p * j) + p := by ring
      omega]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.modEq_zero_iff_dvd.mp hl)

-- Indices beyond `M = pm + m` but below `p²` carry, so their central binomial coefficient
-- vanishes modulo `p`.
private lemma centralBinom_high (h : 2 * m + 1 = p) {k : ℕ} (hk : p * m + m < k) (hk2 : k < p ^ 2) :
    (k.centralBinom : ZMod p) = 0 := by
  have hp := (Fact.out : p.Prime).pos
  have hk' : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
  have hr : k % p < p := Nat.mod_lt k hp
  by_cases hrm : m < k % p
  · rw [hk']; exact centralBinom_carry h _ hrm hr
  · push Not at hrm
    have hj : m < k / p := by
      by_contra hc
      push Not at hc
      have := Nat.mul_le_mul_left p hc
      omega
    have hjp : k / p < p := by
      rw [Nat.div_lt_iff_lt_mul hp, ← sq]; exact hk2
    rw [hk', centralBinom_digit h _ hrm]
    have := centralBinom_carry h 0 hj hjp
    rw [mul_zero, zero_add] at this
    rw [this, zero_mul]

omit [Fact p.Prime] in
private lemma dvd_odd_iff (h : 2 * m + 1 = p) {i : ℕ} (hi : i < p) : p ∣ 2 * i + 1 ↔ i = m := by
  constructor
  · rintro ⟨c, hc⟩
    have h1 : c ≠ 0 := by rintro rfl; omega
    have h2 : c < 2 := by
      by_contra hc2
      push Not at hc2
      have := Nat.mul_le_mul_left p hc2
      omega
    have : c = 1 := by omega
    subst this
    omega
  · rintro rfl; exact ⟨1, by omega⟩

-- The weight of one index modulo `p`.
private def wbar (p i : ℕ) : ZMod p := if p ∣ 2 * i + 1 then ((oddSq p i : ℕ) : ZMod p)⁻¹ else 0

private lemma wbar_block (h : 2 * m + 1 = p) (j : ℕ) {i : ℕ} (hi : i < p) :
    wbar p (p * j + i) = if i = m then (((2 * j + 1) ^ 2 : ℕ) : ZMod p)⁻¹ else 0 := by
  have hd : p ∣ 2 * (p * j + i) + 1 ↔ i = m := by
    rw [show 2 * (p * j + i) + 1 = p * (2 * j) + (2 * i + 1) by ring]
    exact (Nat.dvd_add_right (dvd_mul_right p _)).trans (dvd_odd_iff h hi)
  unfold wbar
  by_cases him : i = m
  · have hdv := hd.mpr him
    simp only [him, ite_true]
    unfold oddSq
    rw [show 2 * (p * j + m) + 1 = p * (2 * j + 1) by rw [← h]; ring]
    simp only [dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
  · have hdv : ¬ p ∣ 2 * (p * j + i) + 1 := mt hd.mp him
    simp only [hdv, him, ite_false]

-- For a prime `p = 2m + 1` and `r ≤ m`, the weights below `pj + r` add up to
-- `∑_{t<j} ((2t+1)²)⁻¹`, with `⁻¹` the inverse of `ZMod p`.
private lemma sum_wbar (h : 2 * m + 1 = p) (j : ℕ) {r : ℕ} (hr : r ≤ m) :
    ∑ i ∈ range (p * j + r), wbar p i = ∑ t ∈ range j, (((2 * t + 1) ^ 2 : ℕ) : ZMod p)⁻¹ := by
  have hblock (j : ℕ) : ∑ i ∈ range (p * j), wbar p i =
      ∑ t ∈ range j, (((2 * t + 1) ^ 2 : ℕ) : ZMod p)⁻¹ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
      congr 1
      rw [sum_eq_single m]
      · rw [wbar_block h j (by omega)]; simp
      · intro i hi him
        rw [wbar_block h j (mem_range.mp hi)]; simp [him]
      · intro hm; exact absurd (mem_range.mpr (by omega)) hm
  rw [sum_range_add, hblock, sum_eq_zero (s := range r), add_zero]
  intro i hi
  rw [mem_range] at hi
  rw [wbar_block h j (by omega)]
  simp only [show i ≠ m by omega, ite_false]

/-! ### The sum modulo `p³` -/

private lemma ker_castHom3 (t : ZMod (p ^ 3))
    (ht : ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) t = 0) :
    ∃ u : ZMod (p ^ 3), t = (p : ZMod (p ^ 3)) * u := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 (Fact.out : p.Prime).ne_zero⟩
  have h0 : ((t.val : ℕ) : ZMod p) = 0 := by
    rw [← ht, ZMod.castHom_apply, ZMod.cast_eq_val]
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h0
  exact ⟨q, by rw [← ZMod.natCast_zmod_val t, hq]; push_cast; ring⟩

private lemma castHom3_natCast_inv {n : ℕ} (hn : Nat.Coprime n p) :
    ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) ((n : ZMod (p ^ 3))⁻¹) =
      ((n : ZMod p))⁻¹ := by
  have h1 : (n : ZMod (p ^ 3)) * (n : ZMod (p ^ 3))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one n (hn.pow_right 3)
  have := congrArg (ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p)) h1
  rw [map_mul, map_natCast, map_one] at this
  exact eq_inv_of_mul_eq_one_right this

private lemma castHom_cubeWeight (h : 2 * m + 1 = p) {k : ℕ} (hk : k ≤ p * m + m) :
    ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) (cubeWeight p k) =
      ∑ i ∈ range k, wbar p i := by
  rw [cubeWeight, map_sum]
  refine sum_congr rfl fun i hi => ?_
  unfold wbar
  split_ifs with hd
  · exact castHom3_natCast_inv (oddSq_coprime (odd_lt_sq h (mem_range.mp hi) hk))
  · exact map_zero _

-- For a prime `p = 2m + 1` and `M = pm + m`, if `∑_{k ≤ M} cₖ C(2k, k) 16^k` vanishes modulo
-- `p`, where `cₖ` are the coefficients of the shifted Legendre polynomial of degree `M`, then it
-- is congruent modulo `p³` to `∑_{k ≤ p(p-1)} C(2k, k)³`.
public theorem cube_sum_modEq (h : 2 * m + 1 = p)
    (hQ : (((∑ k ∈ range (p * m + m + 1),
      (shiftedLegendre (p * m + m)).coeff k * k.centralBinom * 16 ^ k : ℤ)) : ZMod p) = 0) :
    ((∑ k ∈ range (p * (p - 1) + 1), ((2 * k).choose k) ^ 3 : ℕ) : ℤ) ≡
      ∑ k ∈ range (p * m + m + 1),
        (shiftedLegendre (p * m + m)).coeff k * k.centralBinom * 16 ^ k [ZMOD (p : ℤ) ^ 3] := by
  set g := ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) with hg
  have hp3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hgp : g (p : ZMod (p ^ 3)) = 0 := by rw [map_natCast, ZMod.natCast_self]
  have hMN : p * m + m ≤ p * (p - 1) := by
    rw [show p - 1 = 2 * m by omega]; nlinarith
  have hN : p * (p - 1) < p ^ 2 := by
    have := (Fact.out : p.Prime).pos
    rw [sq]; exact Nat.mul_lt_mul_of_pos_left (by omega) this
  -- Reduction of the coefficient identity modulo `p`.
  have hred (k : ℕ) (hk : k ≤ p * m + m) :
      (((shiftedLegendre (p * m + m)).coeff k * k.centralBinom * 16 ^ k : ℤ) : ZMod p) =
        (k.centralBinom : ZMod p) ^ 3 := by
    have := congrArg g (coeff_cube_modEq h hk)
    simp only [map_mul, map_sub, map_one, map_pow, map_intCast, hgp] at this
    push_cast at this ⊢
    rw [show ((shiftedLegendre (p * m + m)).coeff k : ZMod p) * (k.centralBinom : ZMod p) *
      16 ^ k = ((shiftedLegendre (p * m + m)).coeff k : ZMod p) * 16 ^ k * k.centralBinom by ring,
      this]
    ring
  -- The sum of the cubes up to `m` vanishes modulo `p`.
  have hA0 : ∑ r ∈ range (m + 1), (r.centralBinom : ZMod p) ^ 3 = 0 := by
    have hs : ∑ k ∈ range (p * m + m + 1), (k.centralBinom : ZMod p) ^ 3 = 0 := by
      rw [← hQ]; push_cast
      refine (sum_congr rfl fun k hk => ?_).symm
      have := hred k (Nat.lt_succ_iff.mp (mem_range.mp hk))
      push_cast at this; exact this
    rw [sum_digits h _ (fun j r _ hr hrp => by rw [centralBinom_carry h j hr hrp]; ring)] at hs
    have hd : ∑ j ∈ range (m + 1), ∑ r ∈ range (m + 1), ((p * j + r).centralBinom : ZMod p) ^ 3 =
        (∑ r ∈ range (m + 1), (r.centralBinom : ZMod p) ^ 3) *
          ∑ r ∈ range (m + 1), (r.centralBinom : ZMod p) ^ 3 := by
      rw [sum_mul_sum]
      refine sum_congr rfl fun j _ => sum_congr rfl fun r hr => ?_
      rw [centralBinom_digit h j (Nat.lt_succ_iff.mp (mem_range.mp hr))]; ring
    rw [hd] at hs
    exact mul_self_eq_zero.mp hs
  -- The correction term vanishes modulo `p`.
  have hZ : g (∑ k ∈ range (p * m + m + 1),
      ((k.centralBinom : ℕ) : ZMod (p ^ 3)) ^ 3 * cubeWeight p k) = 0 := by
    rw [map_sum, sum_congr rfl (fun k hk => by
      rw [map_mul, map_pow, map_natCast,
        castHom_cubeWeight h (Nat.lt_succ_iff.mp (mem_range.mp hk))])]
    rw [sum_digits h (fun k => (k.centralBinom : ZMod p) ^ 3 * ∑ i ∈ range k, wbar p i)
      (fun j r _ hr hrp => by rw [centralBinom_carry h j hr hrp]; ring)]
    refine sum_eq_zero fun j _ => ?_
    rw [sum_congr rfl (fun r hr => by
      rw [centralBinom_digit h j (Nat.lt_succ_iff.mp (mem_range.mp hr)),
        sum_wbar h j (Nat.lt_succ_iff.mp (mem_range.mp hr))])]
    rw [show ∑ r ∈ range (m + 1), ((j.centralBinom : ZMod p) * r.centralBinom) ^ 3 *
        ∑ t ∈ range j, (((2 * t + 1) ^ 2 : ℕ) : ZMod p)⁻¹ =
        ((j.centralBinom : ZMod p) ^ 3 * ∑ t ∈ range j, (((2 * t + 1) ^ 2 : ℕ) : ZMod p)⁻¹) *
          ∑ r ∈ range (m + 1), (r.centralBinom : ZMod p) ^ 3 by
      rw [mul_sum]; exact sum_congr rfl fun r _ => by ring, hA0, mul_zero]
  obtain ⟨u, hu⟩ := ker_castHom3 _ hZ
  rw [show (p : ℤ) ^ 3 = ((p ^ 3 : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  simp only [← Nat.centralBinom_eq_two_mul_choose]
  rw [show p * (p - 1) + 1 = (p * m + m + 1) + (p * (p - 1) - (p * m + m)) by omega,
    sum_range_add, sum_eq_zero (s := range (p * (p - 1) - (p * m + m))), add_zero]
  · have hterm : ∀ k ∈ range (p * m + m + 1),
        ((shiftedLegendre (p * m + m)).coeff k : ZMod (p ^ 3)) * (k.centralBinom : ZMod (p ^ 3)) *
          16 ^ k = (k.centralBinom : ZMod (p ^ 3)) ^ 3 -
            (p : ZMod (p ^ 3)) ^ 2 * ((k.centralBinom : ZMod (p ^ 3)) ^ 3 * cubeWeight p k) := by
      intro k hk
      have := coeff_cube_modEq h (Nat.lt_succ_iff.mp (mem_range.mp hk))
      push_cast at this
      linear_combination (k.centralBinom : ZMod (p ^ 3)) * this
    rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum, hu]
    linear_combination u * hp3
  · intro i hi
    rw [mem_range] at hi
    have h0 : g (((p * m + m + 1 + i).centralBinom : ℕ) : ZMod (p ^ 3)) = 0 := by
      rw [map_natCast]; exact centralBinom_high h (by omega) (by omega)
    obtain ⟨v, hv⟩ := ker_castHom3 _ h0
    rw [hv]
    linear_combination v ^ 3 * hp3

end MathlibExt.NumberTheory.CentralBinomialCubeInternal
