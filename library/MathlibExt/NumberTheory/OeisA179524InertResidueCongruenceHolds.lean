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
The Meta notice covers only adaptation and integration changes.
Original upstream code retains its original notice and license above.
-/

module

public import MathlibExt.NumberTheory.OeisA179524Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import MathlibExt.RingTheory.Polynomial.ShiftedLegendreSquare
import MathlibExt.Data.Nat.Choose.HockeyStickConvolution
import MathlibExt.NumberTheory.ChooseAddModEqPrime

/-!
# The inert-prime sum for OEIS A179524

`MathlibExt.NumberTheory.OeisA179524Wanted.inertResidueCongruence_holds` proves that the first
`p` terms of OEIS A179524 sum to a multiple of `p²` for every prime `p` congruent to 11, 13, 17
or 19 modulo 20. Reflection of binomial columns reduces the sum to a polynomial value. A
coefficient substitution and the shifted Legendre square identity give its vanishing modulo `p`.
A differential equation lifts this to `p²`.

Source: OEIS A179524 (not read; unverified); Z.-W. Sun, "Open Conjectures on Congruences",
arXiv:0911.5665 [math.NT], 2009-2011 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA179524Wanted

/-- Zhi-Wei Sun, July 1, 2010. Source clause 3: for every prime p ≡ 11, 13, 17 or 19 (mod 20),
∑_{k<p} a(k) ≡ 0 (mod p²). -/
def inertResidueCongruence : Prop :=
  ∀ (p : ℕ) (_hp : p.Prime)
    (_h_mod : (p : ℤ) ≡ 11 [ZMOD 20] ∨ (p : ℤ) ≡ 13 [ZMOD 20] ∨
      (p : ℤ) ≡ 17 [ZMOD 20] ∨ (p : ℤ) ≡ 19 [ZMOD 20]),
    ∑ k ∈ Finset.range p, a k ≡ 0 [ZMOD (p : ℤ) ^ 2]

open Finset

private lemma choose_reflect {p : ℕ} (hp : p.Prime) {i s : ℕ} (hi : i < p) (hs : s < p) :
    ((i + s).choose s : ZMod p) = (-1) ^ s * ((p - 1 - i).choose s : ZMod p) := by
  have h := (ZMod.intCast_eq_intCast_iff ..).mpr
    (MetaMathlibExt.choose_add_modEq_prime p hp i hi s)
  rw [Nat.mod_eq_of_lt hs, Nat.add_comm s i, Nat.choose_symm_add] at h
  rw [show p - 1 - i = p - i - 1 by omega]
  split_ifs at h with hl
  · simpa using h
  · simpa [Nat.choose_eq_zero_of_lt (lt_of_not_ge hl)] using h

private lemma choose_square_column {p s : ℕ} (hp : p.Prime) (ho : Odd p) (hs : s < p)
    (he : Even s) :
    ∑ n ∈ range p, (n.choose s : ℤ) ^ 2 ≡
      ((p + s).choose (s + s + 1) : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  let N := p + s - 1
  let f (n : ℕ) : ℤ := n.choose s
  have hN : N + 1 = p + s := by dsimp [N]; omega
  have hsq : ∑ n ∈ range p, f n ^ 2 = ∑ n ∈ Ico s p, f n ^ 2 := by
    refine (sum_subset (fun n hn => mem_range.mpr (mem_Ico.mp hn).2) ?_).symm
    intro n hn hex
    have hns : n < s := by simp only [mem_range, mem_Ico] at hn hex; omega
    simp [f, Nat.choose_eq_zero_of_lt hns]
  have hconv : ∑ n ∈ Ico s p, f n * f (N - n) = ((p + s).choose (s + s + 1) : ℤ) := by
    calc
      _ = ∑ n ∈ range (N + 1), f n * f (N - n) := by
        refine sum_subset (fun n hn => ?_) (fun n hn hex => ?_)
        · have := (mem_Ico.mp hn).2
          rw [mem_range, hN]
          omega
        · by_cases hns : n < s
          · simp [f, Nat.choose_eq_zero_of_lt hns]
          · have hnp : p ≤ n := by simp only [mem_Ico] at hex; omega
            have hlt : N - n < s := by simp only [mem_range] at hn; dsimp [N] at *; omega
            simp [f, Nat.choose_eq_zero_of_lt hlt]
      _ = _ := by
        dsimp [f]
        simp_rw [← Nat.cast_mul]
        rw [← Nat.cast_sum, Nat.sum_range_choose_mul_choose_sub, hN]
  have href : ∑ n ∈ Ico s p, f (N - n) ^ 2 = ∑ n ∈ Ico s p, f n ^ 2 := by
    rw [sum_Ico_reflect (fun j => f j ^ 2) s (by omega : p ≤ N + 1), hN]
    simp
  -- The reflected entries agree modulo p, so their squared difference vanishes modulo p².
  have hpair (n : ℕ) (hn : n ∈ Ico s p) :
      (p : ℤ) ^ 2 ∣ (f n - f (N - n)) ^ 2 := by
    obtain ⟨hsn, hnp⟩ := mem_Ico.mp hn
    have hc := choose_reflect hp (i := n - s) (by omega) hs
    rw [Nat.sub_add_cancel hsn, he.neg_one_pow, one_mul,
      show p - 1 - (n - s) = N - n by dsimp [N]; omega] at hc
    apply pow_dvd_pow_of_dvd
    exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff ..).mp
      hc.symm))
  change (∑ n ∈ range p, f n ^ 2) ≡ _ [ZMOD _]
  rw [hsq, ← hconv, Int.modEq_iff_dvd]
  have hcop : IsCoprime (p : ℤ) 2 := by
    obtain ⟨t, ht⟩ := ho
    exact ⟨1, -(t : ℤ), by rw [ht]; push_cast; ring⟩
  apply (show IsCoprime ((p : ℤ) ^ 2) 2 from hcop.pow_left).dvd_of_dvd_mul_left
  have hd := Finset.dvd_sum hpair
  have heq : ∑ n ∈ Ico s p, (f n - f (N - n)) ^ 2 =
      - (2 * ((∑ n ∈ Ico s p, f n * f (N - n)) - ∑ n ∈ Ico s p, f n ^ 2)) := by
    simp_rw [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, href]
    ring
  simpa only [heq, dvd_neg] using hd

private lemma prime_block_congruence {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ∑ n ∈ range p, a n ≡ ∑ k ∈ range ((p + 1) / 2),
      (-4 : ℤ) ^ k * ((2 * k).choose k : ℤ) ^ 2 *
        ((p + 2 * k).choose (4 * k + 1) : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  let w (k : ℕ) : ℤ := (-4 : ℤ) ^ k * ((2 * k).choose k : ℤ) ^ 2
  let t (n k : ℕ) : ℤ := w k * (n.choose (2 * k) : ℤ) ^ 2
  have hrow (n : ℕ) (hn : n ∈ range p) : a n = ∑ k ∈ range p, t n k := by
    rw [a]
    have hn' := mem_range.mp hn
    calc
      _ = ∑ k ∈ range (n + 1), t n k := by
        apply sum_congr rfl
        intro k _
        have hchoose := Nat.choose_mul (n := n) (k := 2 * k) (s := k) (by omega)
        rw [show 2 * k - k = k by omega] at hchoose
        dsimp [t, w]
        calc
          _ = (-4 : ℤ) ^ k * ((n.choose k * (n - k).choose k : ℕ) : ℤ) ^ 2 := by
            push_cast
            ring
          _ = _ := by
            rw [← hchoose, Nat.cast_mul]
            ring
      _ = _ := by
        refine sum_subset (range_mono (by omega)) fun k hk hex => ?_
        have hnk : n < 2 * k := by simp only [mem_range] at hex; omega
        simp [t, Nat.choose_eq_zero_of_lt hnk]
  rw [sum_congr rfl hrow, sum_comm]
  have hcut : range ((p + 1) / 2) ⊆ range p := range_mono (by have := hp.two_le; omega)
  rw [← sum_subset hcut (fun k _ hex => sum_eq_zero fun n hn => by
    have hnk : n < 2 * k := by simp only [mem_range] at hex hn; omega
    simp [t, Nat.choose_eq_zero_of_lt hnk])]
  apply Int.ModEq.sum
  intro k hk
  have hkp : 2 * k < p := by simp only [mem_range] at hk; omega
  dsimp only [t]
  rw [← mul_sum]
  have h := choose_square_column hp ho hkp (even_two_mul k)
  simpa only [show 2 * k + 2 * k + 1 = 4 * k + 1 by omega] using h.mul_left (w k)

private lemma central_reflection {p h : ℕ} [Fact p.Prime] (hp : 2 * h + 1 = p)
    (j : ℕ) (hj : j ≤ h) :
    (16 : ZMod p) ^ j * (h - j).centralBinom = (h.centralBinom : ZMod p) * j.centralBinom := by
  have hb (n : ℕ) :
      ((n : ZMod p) + 1) * (n + 1).centralBinom =
        2 * (2 * (n : ZMod p) + 1) * n.centralBinom := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) (Nat.succ_mul_centralBinom_succ n)
  induction j with
  | zero => simp
  | succ j ih =>
    let l := h - (j + 1)
    have hl : l + 1 = h - j := by dsimp [l]; omega
    have hp' : 2 * (l + j + 1) + 1 = p := by dsimp [l]; omega
    have hzero : 2 * ((l : ZMod p) + j + 1) + 1 = 0 := by
      have hz := (congrArg (Nat.cast : ℕ → ZMod p) hp').trans (ZMod.natCast_self p)
      simpa using hz
    -- At complementary indices the two central binomial recurrences run in opposite directions.
    have hlb := hb l
    have step : 16 * ((j : ZMod p) + 1) * l.centralBinom =
        2 * (2 * (j : ZMod p) + 1) * (l + 1).centralBinom := by
      linear_combination 4 * hlb +
        (8 * (l.centralBinom : ZMod p) - 2 * ((l + 1).centralBinom : ZMod p)) * hzero
    have hne : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    apply mul_left_cancel₀ hne
    rw [← hl] at ih
    change _ * (16 ^ (j + 1) * (l.centralBinom : ZMod p)) = _
    rw [Nat.cast_add_one, pow_succ]
    linear_combination 16 ^ j * step - (h.centralBinom : ZMod p) * hb j +
      (2 * (2 * (j : ZMod p) + 1)) * ih (by omega)

private lemma reverse_column {p h k j : ℕ} [Fact p.Prime] (hp : 2 * h + 1 = p)
    (hkj : k + j = h) :
    ((p + 2 * k).choose (4 * k + 1) : ZMod p) = ((4 * j).choose (2 * j) : ZMod p) := by
  have hkp : 2 * k < p := by omega
  have hjp : 2 * j < p := by omega
  have hsym : (p + 2 * k).choose (4 * k + 1) = (p + 2 * k).choose (2 * j) := by
    rw [← Nat.choose_symm (show 4 * k + 1 ≤ p + 2 * k by omega)]
    congr 1
    omega
  rw [hsym]
  have hluc := (ZMod.natCast_eq_natCast_iff ..).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p + 2 * k) (k := 2 * j))
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hkp, Nat.mod_eq_of_lt hjp,
    Nat.div_eq_of_lt hjp, Nat.choose_zero_right, mul_one] at hluc
  rw [hluc]
  have hrefl := choose_reflect (Fact.out : p.Prime) hjp hjp
  simpa only [show 2 * j + 2 * j = 4 * j by omega, (even_two_mul j).neg_one_pow,
    one_mul, show p - 1 - 2 * j = 2 * k by omega] using hrefl.symm

private lemma prime_block_mod_prime {p h : ℕ} [Fact p.Prime] (hp : 2 * h + 1 = p) :
    (∑ n ∈ range p, (a n : ZMod p)) =
      (-4 : ZMod p) ^ h * ∑ j ∈ range (h + 1),
        (j.centralBinom : ZMod p) ^ 2 * (4 * j).choose (2 * j) / (-1024) ^ j := by
  have hpr : p.Prime := Fact.out
  have ho : Odd p := ⟨h, by omega⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := hpr.two_le; omega)
  have hden : (-1024 : ZMod p) ≠ 0 := by
    rw [show (-1024 : ZMod p) = -(2 ^ 10) by norm_num]
    exact neg_ne_zero.mpr (pow_ne_zero _ htwo)
  have hb : (h.centralBinom : ZMod p) ^ 2 = 1 := by
    have hc := choose_reflect hpr (i := h) (s := h) (by omega) (by omega)
    rw [show p - 1 - h = h by omega, Nat.choose_self, Nat.cast_one, mul_one] at hc
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hc, ← pow_mul]
    rw [Nat.mul_comm, (even_two_mul h).neg_one_pow]
  have hm := (prime_block_congruence hpr ho).of_dvd (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0))
  have hsum := (ZMod.intCast_eq_intCast_iff ..).mpr hm
  push_cast at hsum
  rw [show (p + 1) / 2 = h + 1 by omega] at hsum
  rw [hsum, ← sum_range_reflect _ (h + 1), mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjh := mem_range_succ_iff.mp hj
  let k := h - j
  have hkj : k + j = h := by dsimp [k]; omega
  simp only [Nat.add_sub_cancel]
  change (-4 : ZMod p) ^ k * (k.centralBinom : ZMod p) ^ 2 *
      ((p + 2 * k).choose (4 * k + 1) : ZMod p) = _
  rw [reverse_column hp hkj, ← mul_div_assoc, eq_div_iff (pow_ne_zero j hden)]
  have hc := central_reflection hp j hjh
  change (16 : ZMod p) ^ j * k.centralBinom = h.centralBinom * j.centralBinom at hc
  have hsq : ((16 : ZMod p) ^ j * k.centralBinom) ^ 2 = (j.centralBinom : ZMod p) ^ 2 := by
    rw [hc, mul_pow, hb, one_mul]
  have hd : (-1024 : ZMod p) ^ j = (-4) ^ j * (16 ^ j) ^ 2 := by
    rw [pow_right_comm (16 : ZMod p), ← mul_pow]
    norm_num
  rw [hd, ← hkj, pow_add, ← hsq]
  ring

open Polynomial

section PolynomialCoefficients

variable {K : Type*} [Field K]

private noncomputable def binaryEval (f A B : K[X]) (n : ℕ) : K[X] :=
  ∑ i ∈ range (n + 1), C (f.coeff i) * A ^ i * B ^ (n - i)

private lemma binaryEval_fraction (f A B : K[X]) (n : ℕ) (hd : f.natDegree ≤ n) (hb : B ≠ 0) :
    let φ := algebraMap K[X] (RatFunc K)
    φ (binaryEval f A B n) = φ B ^ n * f.eval₂ (algebraMap K (RatFunc K)) (φ A / φ B) := by
  dsimp only
  let φ := algebraMap K[X] (RatFunc K)
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have hb' : φ B ≠ 0 := fun he => hb (hφ (he.trans (map_zero φ).symm))
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd)]
  simp only [binaryEval, map_sum, map_mul, map_pow, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hin := mem_range_succ_iff.mp hi
  change φ (C (f.coeff i)) * φ A ^ i * φ B ^ (n - i) = _
  rw [div_pow, show algebraMap K (RatFunc K) (f.coeff i) = φ (C (f.coeff i)) by rfl]
  change φ (C (f.coeff i)) * φ A ^ i * φ B ^ (n - i) =
    φ B ^ n * (φ (C (f.coeff i)) * (φ A ^ i / φ B ^ i))
  rw [show φ B ^ n = φ B ^ (n - i) * φ B ^ i by rw [← pow_add, Nat.sub_add_cancel hin]]
  field_simp [hb']

private lemma inert_index {p h e d : ℕ} (hp : p = 2 * h + 1)
    (hr : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19)
    (hd : d = 0 ∨ d = 1 ∨ d = 3 ∨ d = 4) (he : e ≤ h) :
    ¬ p ∣ h + 10 * e + d + 1 := by
  rintro ⟨m, hm⟩
  have hp0 : 0 < p := by omega
  have hm0 : 0 < m := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hm
  have hmle : m ≤ 5 := by
    by_contra! hm6
    have hmul := Nat.mul_le_mul_left p (show 6 ≤ m by omega)
    rcases hd with h | h | h | h <;> omega
  interval_cases m <;> rcases hd with h | h | h | h <;>
    rcases hr with hp' | hp' | hp' | hp' <;> omega

private lemma sparse_coeff {p h : ℕ} [Fact p.Prime] [CharP K p] (hp : p = 2 * h + 1)
    (hr : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19)
    (r : K) (d : ℕ) (hd : d = 0 ∨ d = 1 ∨ d = 3 ∨ d = 4) (m : ℕ) (hm : p ∣ m + 1) :
    (((X ^ 2 + 1 + C r * X : K[X]) ^ p) * X ^ d *
      (X * (X ^ 10 + 1)) ^ h).coeff m = 0 := by
  rw [add_pow_char, add_pow_char, mul_pow, mul_pow, ← pow_mul, add_pow (X ^ 10 : K[X]) 1]
  simp only [one_pow, mul_one, ← pow_mul, mul_sum, finsetSum_coeff]
  apply sum_eq_zero
  intro e he
  have hn := inert_index hp hr hd (mem_range_succ_iff.mp he)
  have hne (k : ℕ) : k * p + (d + h + 10 * e) ≠ m := by
    rintro rfl
    apply hn
    rw [show k * p + (d + h + 10 * e) + 1 = k * p + (h + 10 * e + d + 1) by omega] at hm
    exact (Nat.dvd_add_right (Nat.dvd_mul_left p k)).mp hm
  have hterm (k : ℕ) (b : K) :
      (C b * X ^ (k * p + (d + h + 10 * e))).coeff m = 0 := by
    simp [coeff_X_pow, Ne.symm (hne k)]
  rw [show (X ^ (2 * p) + 1 + C r ^ p * X ^ p) * X ^ d *
      (X ^ h * (X ^ (10 * e) * (h.choose e : K[X]))) =
      C (h.choose e : K) * X ^ (2 * p + (d + h + 10 * e)) +
      C (h.choose e : K) * X ^ (0 * p + (d + h + 10 * e)) +
      C (r ^ p * h.choose e) * X ^ (1 * p + (d + h + 10 * e)) by
        simp only [pow_add, map_natCast, map_mul, map_pow, zero_mul, one_mul, pow_zero]
        ring]
  simp only [coeff_add, hterm, add_zero]

-- A differentiated term has zero coefficient at index 7p − 1. Only the input degree p − 1
-- can survive, and there the leading coefficient of the substituted term is nonzero.
private lemma critical_coeff {p h : ℕ} [Fact p.Prime] [CharP K p] (hp : p = 2 * h + 1)
    (f A B D : K[X]) (hd : D = derivative A * B - A * derivative B)
    (hA : A.natDegree = 4) (hB : B.natDegree = 3) (hD : D.natDegree = 6)
    (hc : (D * binaryEval f A B (4 * h)).coeff (7 * p - 1) = 0) : f.coeff (p - 1) = 0 := by
  have hp0 := (Fact.out : p.Prime).pos
  have hA0 : A ≠ 0 := by rintro rfl; simp at hA
  have hB0 : B ≠ 0 := by rintro rfl; simp at hB
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  simp only [binaryEval, mul_sum, finsetSum_coeff] at hc
  rw [sum_eq_single (p - 1)] at hc
  · rw [show 4 * h - (p - 1) = p - 1 by omega] at hc
    let G := D * A ^ (p - 1) * B ^ (p - 1)
    have hg : G ≠ 0 := mul_ne_zero (mul_ne_zero hD0 (pow_ne_zero _ hA0)) (pow_ne_zero _ hB0)
    have hgdeg : G.natDegree = 7 * p - 1 := by
      dsimp [G]
      rw [natDegree_mul (mul_ne_zero hD0 (pow_ne_zero _ hA0)) (pow_ne_zero _ hB0),
        natDegree_mul hD0 (pow_ne_zero _ hA0), natDegree_pow, natDegree_pow, hD, hA, hB]
      omega
    have h' : (C (f.coeff (p - 1)) * G).coeff (7 * p - 1) = 0 := by
      rw [show C (f.coeff (p - 1)) * G = D * (C (f.coeff (p - 1)) * A ^ (p - 1) * B ^ (p - 1)) by
        dsimp [G]; ring]
      exact hc
    rw [← hgdeg, coeff_C_mul, coeff_natDegree] at h'
    exact (mul_eq_zero.mp h').resolve_right (leadingCoeff_ne_zero.mpr hg)
  · intro i hi hne
    let j := 4 * h - i
    have hij : i + j = 4 * h := by dsimp [j]; have := mem_range_succ_iff.mp hi; omega
    have hcast : (j + 1 : K) = -(i + 1 : K) := by
      have hz : ((i + j + 2 : ℕ) : K) = 0 := by
        rw [show i + j + 2 = 2 * p by omega, Nat.cast_mul, CharP.cast_eq_zero K p, mul_zero]
      push_cast at hz
      linear_combination hz
    have hin : (i + 1 : K) ≠ 0 := by
      rw [← Nat.cast_add_one, Ne, CharP.cast_eq_zero_iff K p]
      rintro ⟨m, hm⟩
      rcases m with _ | _ | m
      · simp at hm
      · simp at hm; omega
      · have hh := Nat.mul_le_mul_left p (show 2 ≤ m + 1 + 1 by omega)
        omega
    have diff : derivative (A ^ (i + 1) * B ^ (j + 1)) =
        C (i + 1 : K) * (D * A ^ i * B ^ j) := by
      rw [derivative_mul, derivative_pow, derivative_pow, Nat.add_sub_cancel,
        Nat.add_sub_cancel, hd, pow_succ, pow_succ]
      simp only [Nat.cast_add_one, hcast, map_neg]
      ring
    have hz := congrArg (fun g : K[X] => g.coeff (7 * p - 1)) diff
    have hz' : ((7 * p - 1 : ℕ) : K) + 1 = 0 := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega), Nat.cast_mul, CharP.cast_eq_zero K p,
        mul_zero]
    simp only [coeff_derivative, coeff_C_mul, hz', mul_zero] at hz
    have hzero := (mul_eq_zero.mp hz.symm).resolve_left hin
    change (D * (C _ * A ^ i * B ^ j)).coeff _ = 0
    rw [show D * (C (f.coeff i) * A ^ i * B ^ j) = C (f.coeff i) * (D * A ^ i * B ^ j) by ring,
      coeff_C_mul, hzero, mul_zero]
  · intro hi
    exact (hi (mem_range.mpr (by omega))).elim

-- Clearing denominators in the substitution A/B gives a p-th power times a sparse polynomial.
-- The factor X¹⁰ + 1 comes from (v + v⁻¹)⁵ − 5(v + v⁻¹)³ + 5(v + v⁻¹) = v⁵ + v⁻⁵.
private lemma inert_cubic_coeff {p h : ℕ} [Fact p.Prime] [CharP K p] (hp : p = 2 * h + 1)
    (hr : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19)
    (r : K) (hr4 : r ^ 4 = 5) (hr0 : r ≠ 0) :
    ((X ^ 2 - 4 * X + C (2 - r ^ 2) : K[X]) ^ h).coeff h = 0 := by
  let U : K[X] := X ^ 2 + 1 + C r * X
  let A := U ^ 2
  let B : K[X] := C r * X * (X ^ 2 + 1)
  let Q : K[X] := (X ^ 2 + 1 - C r * X) * (X ^ 2 - 1)
  let D := C r * U * Q
  let T := (X * (X ^ 10 + 1) : K[X])
  let c := C (2 - r ^ 2)
  let f := (X * (X ^ 2 - 4 * X + c)) ^ h
  have hA : A.natDegree = 4 := by dsimp [A, U]; compute_degree!
  have hB : B.natDegree = 3 := by
    dsimp [B]
    compute_degree!
  have hD : D.natDegree = 6 := by
    dsimp [D, U, Q]
    compute_degree!
  have hB0 : B ≠ 0 := by rintro h; rw [h] at hB; simp at hB
  have hdiff : D = derivative A * B - A * derivative B := by
    dsimp [D, A, U, B, Q]
    simp [derivative_mul, derivative_add, derivative_pow, map_ofNat]; ring
  have hr' : C r ^ 4 = (5 : K[X]) := by
    rw [← map_pow, hr4, map_ofNat]
  have hf : B * A * (A ^ 2 - 4 * A * B + c * B ^ 2) = C r * U ^ 2 * T := by
    dsimp [B, A, c, U, T]
    simp only [map_sub, map_ofNat, map_pow]
    ring_nf
    simp only [show C r ^ 5 = C r * 5 by rw [pow_succ', hr'],
      show C r ^ 6 = C r ^ 2 * 5 by rw [show 6 = 2 + 4 by decide, pow_add, hr'],
      show C r ^ 7 = C r ^ 3 * 5 by rw [show 7 = 3 + 4 by decide, pow_add, hr']]
    ring
  have heval : binaryEval f A B (4 * h) = (C r * U ^ 2 * T) ^ h := by
    let φ := algebraMap K[X] (RatFunc K)
    have hinj : Function.Injective φ := IsFractionRing.injective _ _
    apply hinj
    rw [binaryEval_fraction f A B _ (by dsimp [f, c]; compute_degree; omega) hB0, ← hf,
      map_pow φ _ h]
    change φ B ^ (4 * h) * f.eval₂ _ (φ A / φ B) = φ _ ^ h
    simp only [f, eval₂_pow, eval₂_mul, eval₂_add, eval₂_sub, eval₂_X, eval₂_ofNat, eval₂_C,
      pow_mul, ← mul_pow, c, map_mul, map_add, map_sub, map_pow, map_ofNat]
    congr 1
    have hb : φ B ≠ 0 := fun e => hB0 (hinj (e.trans (map_zero φ).symm))
    change _ = _ * (_ - _ + (2 - algebraMap K (RatFunc K) r ^ 2) * _)
    field_simp
  have hQ : Q = X ^ 4 - C r * X ^ 3 + C r * X - 1 := by dsimp [Q]; ring
  have hcoeff (d : ℕ) (hd : d = 0 ∨ d = 1 ∨ d = 3 ∨ d = 4) :
      (U ^ p * X ^ d * T ^ h).coeff (7 * p - 1) = 0 := by
    apply sparse_coeff hp hr r d hd
    rw [Nat.sub_add_cancel (by have := (Fact.out : p.Prime).pos; omega)]
    exact Nat.dvd_mul_left _ _
  have hw : (D * binaryEval f A B (4 * h)).coeff (7 * p - 1) = 0 := by
    rw [heval, show D * (C r * U ^ 2 * T) ^ h =
        C (r ^ (h + 1)) * (U ^ p * Q * T ^ h) by
          dsimp [D]; rw [hp]; simp only [map_pow, mul_pow, pow_succ, pow_mul, map_mul]; ring]
    rw [coeff_C_mul, hQ]
    have e : U ^ p * (X ^ 4 - C r * X ^ 3 + C r * X - 1) * T ^ h =
        U ^ p * X ^ 4 * T ^ h - C r * (U ^ p * X ^ 3 * T ^ h) +
        C r * (U ^ p * X ^ 1 * T ^ h) - U ^ p * X ^ 0 * T ^ h := by ring
    rw [e]
    simp only [coeff_sub, coeff_add, coeff_C_mul, hcoeff 4 (by decide), hcoeff 3 (by decide),
      hcoeff 1 (by decide), hcoeff 0 (by decide), mul_zero, sub_zero, add_zero]
  have hc := critical_coeff hp f A B D hdiff hA hB hD hw
  simpa only [f, mul_pow, show p - 1 = h + h by omega, coeff_X_pow_mul, c] using hc

private lemma half_row {p h : ℕ} [Fact p.Prime] [CharP K p] (hp : p = 2 * h + 1)
    {k : ℕ} (hk : k < p) : (k.centralBinom : K) = (-4) ^ k * (h.choose k : K) := by
  have half : 2 * (h : K) + 1 = 0 := by
    exact_mod_cast (show ((2 * h + 1 : ℕ) : K) = 0 by rw [← hp, CharP.cast_eq_zero K p])
  by_cases hkh : k ≤ h
  · induction k with
    | zero => simp
    | succ k ih =>
      have b := congrArg (Nat.cast : ℕ → K) (Nat.succ_mul_centralBinom_succ k)
      have c := congrArg (Nat.cast : ℕ → K) (Nat.choose_succ_right_eq h k)
      have e := ih (by omega) (by omega)
      push_cast [Nat.cast_sub (by omega : k ≤ h)] at b c
      have hu : ((k + 1 : ℕ) : K) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff K p]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hk
      apply mul_left_cancel₀ hu
      rw [Nat.cast_add_one, pow_succ]
      linear_combination b + 4 * (-4 : K) ^ k * c +
        2 * (2 * (k : K) + 1) * e + 2 * (-4 : K) ^ k * (h.choose k : K) * half
  · have hz := (Fact.out : p.Prime).dvd_choose hk (by omega : 2 * k - k < p) (by omega)
    rw [Nat.choose_eq_zero_of_lt (by omega : h < k), Nat.cast_zero, mul_zero]
    exact (CharP.cast_eq_zero_iff K p _).mpr hz

-- Pair consecutive factors in the falling factorial of length 2j. One of the two factors
-- in each pair reflects across p, producing the sign in the shifted Legendre coefficient.
private lemma quarter_row {p h : ℕ} [Fact p.Prime] [CharP K p] (hp : p = 2 * h + 1)
    {j : ℕ} (hj : j ≤ h / 2) :
    4 ^ j * ((shiftedLegendre (h / 2)).coeff j : K) =
      (h.choose (2 * j) : K) * j.centralBinom := by
  let n := h / 2
  let m := p - 1 - n
  have hn : h = 2 * n ∨ h = 2 * n + 1 := by dsimp [n]; omega
  have hm : m + n + 1 = p := by dsimp [m, n]; omega
  have hz : (m : K) + n + 1 = 0 := by
    exact_mod_cast (show ((m + n + 1 : ℕ) : K) = 0 by rw [hm, CharP.cast_eq_zero K p])
  have hp' : 2 * (h : K) + 1 = 0 := by
    exact_mod_cast (show ((2 * h + 1 : ℕ) : K) = 0 by rw [← hp, CharP.cast_eq_zero K p])
  have pair (i : ℕ) : ((h : K) - 2 * i) * (h - 2 * i - 1) =
      4 * (n - (i : K)) * (m - (i : K)) := by
    rcases hn with h0 | h1
    · have he : (h : K) = 2 * n := by simpa using congrArg (Nat.cast : ℕ → K) h0
      rw [he] at hp' ⊢
      linear_combination (n - (i : K)) * (2 * hp' - 4 * hz)
    · have he : (h : K) = 2 * n + 1 := by simpa using congrArg (Nat.cast : ℕ → K) h1
      rw [he] at hp' ⊢
      linear_combination (n - (i : K)) * (2 * hp' - 4 * hz)
  have hd : (h.descFactorial (2 * j) : K) =
      4 ^ j * (n.descFactorial j : K) * (m.descFactorial j : K) := by
    induction j with
    | zero => simp
    | succ i ih =>
      have hi := ih (by omega)
      rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega]
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ h, Nat.descFactorial_succ n,
        Nat.descFactorial_succ m]
      push_cast [Nat.cast_sub (by omega : 2 * i + 1 ≤ h), Nat.cast_sub (by omega : 2 * i ≤ h),
        Nat.cast_sub (by dsimp [n]; omega : i ≤ n), Nat.cast_sub (by dsimp [m, n]; omega : i ≤ m)]
      rw [hi, pow_succ]
      linear_combination 4 ^ i * (n.descFactorial i : K) * (m.descFactorial i : K) * pair i
  have hfac : (j.factorial : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p, (Fact.out : p.Prime).dvd_factorial]
    omega
  have hbin := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
  rw [show 2 * j - j = j by omega] at hbin
  simp only [Nat.descFactorial_eq_factorial_mul_choose, ← hbin, Nat.cast_mul] at hd
  have hr := choose_reflect (Fact.out : p.Prime) (i := n) (s := j) (by omega) (by omega)
  have hh := congrArg (ZMod.castHom (dvd_refl p) K) hr
  simp only [map_natCast, map_mul, map_pow, map_neg, map_one] at hh
  change ((n + j).choose j : K) = (-1) ^ j * (m.choose j : K) at hh
  rw [coeff_shiftedLegendre, Nat.choose_symm_add]
  push_cast
  change 4 ^ j * ((-1 : K) ^ j * (n.choose j : K) * ((n + j).choose j : K)) = _
  rw [hh]
  have hs : ((-1 : K) ^ j) ^ 2 = 1 := by rw [pow_right_comm, neg_one_sq, one_pow]
  apply mul_left_cancel₀ (pow_ne_zero 2 hfac)
  rw [Nat.centralBinom_eq_two_mul_choose]
  linear_combination -hd +
    ((j.factorial : K) ^ 2 * 4 ^ j * (n.choose j : K) * (m.choose j : K)) * hs

private lemma legendre_vanish {p h : ℕ} [Fact p.Prime] [CharP K p] (hp : p = 2 * h + 1)
    (hr : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19)
    (r : K) (hr4 : r ^ 4 = 5) (hr0 : r ≠ 0) (hfour : (4 : K) ≠ 0) :
    (shiftedLegendre (h / 2)).eval₂ (Int.castRingHom K) ((2 - r ^ 2) / 4) = 0 := by
  let d := 2 - r ^ 2
  have hzero := inert_cubic_coeff hp hr r hr4 hr0
  have hbase : (X ^ 2 - 4 * X + C d : K[X]) = C d + X * (X + C (-4)) := by
    simp only [map_neg, map_ofNat]; ring
  change ((X ^ 2 - 4 * X + C d) ^ h).coeff h = 0 at hzero
  rw [hbase, add_pow, finsetSum_coeff] at hzero
  apply mul_left_cancel₀ (pow_ne_zero h (neg_ne_zero.mpr hfour))
  rw [mul_zero, ← hzero]
  rw [eval₂_eq_sum_range' _ (lt_of_le_of_lt (le_of_eq (natDegree_shiftedLegendre _))
    (Nat.lt_succ_self _)), mul_sum]
  apply Eq.trans _ (sum_subset (range_mono (by omega : h / 2 + 1 ≤ h + 1)) ?_)
  · apply sum_congr rfl
    intro j hj
    have hle := mem_range_succ_iff.mp hj
    have hpair := Nat.choose_mul (n := h) (k := 2 * j) (s := j) (by omega)
    rw [show 2 * j - j = j by omega] at hpair
    have hc := quarter_row (K := K) hp hle
    rw [Nat.centralBinom_eq_two_mul_choose, ← Nat.cast_mul, hpair, Nat.cast_mul] at hc
    rw [coeff_mul_natCast, mul_pow, ← C_pow, coeff_C_mul, coeff_X_pow_mul',
      ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self (by omega), coeff_X_add_C_pow]
    change (-4 : K) ^ h * (((shiftedLegendre _).coeff j : K) * (d / 4) ^ j) = _
    rw [show (-4 : K) ^ h = (-4) ^ (h - j - j) * ((4 : K) ^ j) ^ 2 by
      conv_lhs => rw [show h = (h - j - j) + 2 * j by omega, pow_add, pow_mul]
      rw [pow_right_comm (4 : K) j 2, neg_sq]]
    rw [div_pow]
    field_simp [hfour]
    linear_combination d ^ j * hc
  · intro j hj hnj
    have hj' := mem_range_succ_iff.mp hj
    have hj'' : h - j < j := by simp only [mem_range] at hnj; omega
    rw [coeff_mul_natCast, mul_pow, ← C_pow, coeff_C_mul, coeff_X_pow_mul',
      ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self hj', coeff_X_add_C_pow,
      Nat.choose_eq_zero_of_lt hj'']
    simp

private lemma inert_hypergeometric {p h : ℕ} [Fact p.Prime] [CharP K p] (hp : p = 2 * h + 1)
    (hr : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19)
    (r : K) (hr4 : r ^ 4 = 5) (hr0 : r ≠ 0) (htwo : (2 : K) ≠ 0) :
    (∑ j ∈ range (h + 1),
      (j.centralBinom : K) ^ 2 * (4 * j).choose (2 * j) / (-1024) ^ j) = 0 := by
  let x : K := (2 - r ^ 2) / 4
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by norm_num]; exact pow_ne_zero _ htwo
  have hden : (-1024 : K) ≠ 0 := by
    rw [show (-1024 : K) = -(2 ^ 10) by norm_num]
    exact neg_ne_zero.mpr (pow_ne_zero _ htwo)
  have hscale : x * (1 - x) * (-1024) = (4 : K) * 16 := by
    dsimp [x]
    field_simp [h4]
    linear_combination 1024 * hr4
  have he := congrArg (eval₂RingHom (Int.castRingHom K) x) (shiftedLegendre_sq (h / 2))
  simp only [map_sum, map_mul, map_sub, map_one, map_pow, coe_eval₂RingHom, eval₂_C, eval₂_X,
    Int.coe_castRingHom, Int.cast_natCast] at he
  rw [legendre_vanish hp hr r hr4 hr0 h4, zero_pow (by decide : 2 ≠ 0)] at he
  rw [he]
  have cut := range_mono (show h / 2 + 1 ≤ h + 1 by omega)
  rw [← sum_subset cut (fun j hj hn => by
    have hjh := mem_range_succ_iff.mp hj
    have hlt : h < 2 * j := by simp only [mem_range] at hn; omega
    have hz := half_row (K := K) hp (k := 2 * j) (by omega)
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero,
      Nat.centralBinom_eq_two_mul_choose, show 2 * (2 * j) = 4 * j by omega] at hz
    rw [hz, mul_zero, zero_div])]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range_succ_iff.mp hj
  have hc := quarter_row (K := K) hp hj'
  have hb := half_row (K := K) hp (k := 2 * j) (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (2 * j) = 4 * j by omega, pow_mul,
    show (-4 : K) ^ 2 = 16 by norm_num] at hb
  rw [hb, div_eq_iff (pow_ne_zero _ hden)]
  rw [mul_assoc (_ * _) _ ((-1024 : K) ^ j), ← mul_pow, hscale, mul_pow]
  linear_combination -(j.centralBinom : K) * 16 ^ j * hc

end PolynomialCoefficients

private lemma inert_block_mod_prime {p h : ℕ} [Fact p.Prime] (hp : p = 2 * h + 1)
    (hr : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) :
    (∑ n ∈ range p, (a n : ZMod p)) = 0 := by
  let K := AlgebraicClosure (ZMod p)
  have hlarge : 5 < p := by rcases hr with hr | hr | hr | hr <;> omega
  have hn (n : ℕ) (h0 : 0 < n) (hnp : n < p) : (n : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt h0 hnp
  obtain ⟨r, hr4⟩ := IsAlgClosed.exists_pow_nat_eq (5 : K) (by decide : 0 < 4)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hn 5 (by decide) hlarge (by simpa using hr4.symm)
  rw [prime_block_mod_prime hp.symm]
  suffices hsum : (∑ j ∈ range (h + 1),
      (j.centralBinom : ZMod p) ^ 2 * (4 * j).choose (2 * j) / (-1024) ^ j) = 0 by
    rw [hsum, mul_zero]
  apply (algebraMap (ZMod p) K).injective
  simpa only [map_sum, map_div₀, map_mul, map_pow, map_natCast, map_neg, map_ofNat, map_zero]
    using inert_hypergeometric hp hr r hr4 hr0 (hn 2 (by decide) (by omega))

private def column (p k : ℕ) : ℕ := k.centralBinom ^ 2 * (p + 2 * k).choose (4 * k + 1)

private noncomputable def block (R : Type*) [CommRing R] (p h : ℕ) : R[X] :=
  ∑ k ∈ range (h + 1), monomial k (column p k : R)

private lemma block_coeff (R : Type*) [CommRing R] (p h i : ℕ) :
    (block R p h).coeff i = if i ≤ h then (column p i : R) else 0 := by
  classical
  simp only [block, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, sum_ite_eq',
    mem_range_succ_iff]

private lemma block_eval {p h : ℕ} [Fact p.Prime] (hp : p = 2 * h + 1) :
    (block (ZMod (p ^ 2)) p h).eval (-4) = ∑ n ∈ range p, (a n : ZMod (p ^ 2)) := by
  have hb := prime_block_congruence (Fact.out : p.Prime) (show Odd p from ⟨h, hp⟩)
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff] at hb
  rw [show (p + 1) / 2 = h + 1 by omega] at hb
  push_cast at hb
  rw [hb]
  simp only [block, eval_finsetSum, eval_monomial, column, Nat.cast_mul, Nat.cast_pow,
    Nat.centralBinom_eq_two_mul_choose]
  apply sum_congr rfl
  intro k _
  ring

private lemma choose_step (r s : ℕ) :
    ((r + 1) * (r + 2) * (r + 3) * (r + 4)) * (r + s + 4).choose (r + 4) =
      ((r + s + 4) * (r + s + 3) * (s + 2) * (s + 1)) * (r + s + 2).choose r := by
  have c₁ := Nat.choose_mul_factorial_mul_factorial (show r + 4 ≤ r + s + 4 by omega)
  have c₂ := Nat.choose_mul_factorial_mul_factorial (show r ≤ r + s + 2 by omega)
  rw [show r + s + 4 - (r + 4) = s by omega] at c₁
  rw [show r + s + 2 - r = s + 2 by omega] at c₂
  simp only [Nat.factorial_succ (r + 3), Nat.factorial_succ (r + 2), Nat.factorial_succ (r + 1),
    Nat.factorial_succ r, Nat.factorial_succ (r + s + 3), Nat.factorial_succ (r + s + 2)] at c₁
  simp only [Nat.factorial_succ (s + 1), Nat.factorial_succ s] at c₂
  apply Nat.eq_of_mul_eq_mul_right (show 0 < r.factorial * s.factorial by positivity)
  nlinarith only [c₁, congrArg ((r + s + 4) * (r + s + 3) * ·) c₂]

private lemma small_unit {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) (hlt : n < p) :
    IsUnit (n : ZMod (p ^ 2)) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0 < 2)).mpr
    (Nat.not_dvd_of_pos_of_lt hn hlt)

private lemma column_rec {p h k : ℕ} [Fact p.Prime] (hp : p = 2 * h + 1) (hk : k < h) :
    let R := ZMod (p ^ 2)
    ((k : R) + 1) * (4 * (k : R) + 3) * (4 * (k : R) + 5) * (column p (k + 1) : R) =
      2 * (2 * (k : R) + 1) ^ 3 * (column p k : R) := by
  dsimp only
  let R := ZMod (p ^ 2)
  let s := p - (2 * k + 3)
  have hs : s + (2 * k + 3) = p := by dsimp [s]; omega
  have c := choose_step (4 * k + 1) s
  rw [show 4 * k + 1 + s + 4 = p + 2 * (k + 1) by omega,
    show 4 * k + 1 + 4 = 4 * (k + 1) + 1 by omega,
    show 4 * k + 1 + s + 2 = p + 2 * k by omega,
    show 4 * k + 1 + s + 3 = p + 2 * k + 1 by omega] at c
  have cast_s : (s : R) = p - 2 * k - 3 := by
    have eqn := congrArg (Nat.cast : ℕ → R) hs
    push_cast at eqn
    linear_combination eqn
  have bc := congrArg (Nat.cast : ℕ → R) c
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, cast_s] at bc
  have bin := congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ k)
  push_cast at bin
  have sq : (p : R) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  have cc : ((4 * (k : R) + 2) * (4 * (k : R) + 3) * (4 * (k : R) + 4) * (4 * (k : R) + 5)) *
      ((p + 2 * (k + 1)).choose (4 * (k + 1) + 1) : R) =
      (2 * (k : R) + 1) ^ 2 * (2 * (k : R) + 2) ^ 2 * ((p + 2 * k).choose (4 * k + 1) : R) := by
    linear_combination bc + ((p + 2 * k).choose (4 * k + 1) : R) *
      ((p : R) ^ 2 - (2 * k + 1) ^ 2 - (2 * k + 2) ^ 2) * sq
  have u₁ := small_unit (p := p) (n := k + 1) (by omega) (by omega)
  have u₂ := small_unit (p := p) (n := 2 * k + 1) (by omega) (by omega)
  have h2 := small_unit (p := p) (n := 2) (by decide) (by omega)
  push_cast at u₁ u₂ h2
  apply ((h2.pow 3).mul ((u₁.pow 2).mul u₂)).mul_left_cancel
  simp only [column, Nat.cast_mul, Nat.cast_pow]
  have bs := congrArg (· ^ 2) bin
  linear_combination ((k : R) + 1) ^ 2 * ((k + 1).centralBinom : R) ^ 2 * cc +
    (2 * (k : R) + 1) ^ 2 * (2 * k + 2) ^ 2 * ((p + 2 * k).choose (4 * k + 1) : R) * bs

section DifferentialEquation

variable {R : Type*} [CommRing R]

private noncomputable def E (f : R[X]) : R[X] := 2 * X * derivative f + f

private lemma coeff_E (f : R[X]) (i : ℕ) : (E f).coeff i = (2 * i + 1) * f.coeff i := by
  cases i with
  | zero => simp [E, mul_assoc]
  | succ i =>
    simp only [E, mul_assoc, coeff_add, ← C_ofNat (R := R) 2, coeff_C_mul, coeff_X_mul,
      coeff_derivative, Nat.cast_succ]
    ring

private lemma half_square {p h : ℕ} (hp : p = 2 * h + 1) :
    (2 * (h : ZMod (p ^ 2)) + 1) ^ 2 = 0 := by
  have hcast := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hp.symm
  push_cast at hcast
  rw [hcast, ← Nat.cast_pow]
  exact ZMod.natCast_self _

private lemma block_ode {p h : ℕ} [Fact p.Prime] (hp : p = 2 * h + 1) :
    let f := block (ZMod (p ^ 2)) p h
    4 * (1 - X) * E (E (E f)) = 12 * E (E f) - 11 * E f + 3 * f := by
  dsimp only
  set f := block (ZMod (p ^ 2)) p h
  rw [show 4 * (1 - X) * E (E (E f)) = 4 * E (E (E f)) - 4 * (X * E (E (E f))) by ring]
  ext i
  cases i with
  | zero =>
    simp [coeff_E, ← C_ofNat (R := ZMod (p ^ 2))]; ring
  | succ k =>
    simp only [coeff_sub, coeff_add, ← C_ofNat (R := ZMod (p ^ 2)) 4, ← C_ofNat (R := _) 12,
      ← C_ofNat (R := _) 11, ← C_ofNat (R := _) 3, coeff_C_mul, coeff_X_mul, coeff_E,
      Nat.cast_succ, f, block_coeff]
    by_cases hk : k < h
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      linear_combination 2 * column_rec hp hk
    · rw [ite_eq_right (by omega : ¬k + 1 ≤ h)]
      by_cases he : k = h
      · subst k
        rw [ite_eq_left le_rfl]
        have hz := half_square hp
        linear_combination -4 * (2 * (h : ZMod (p ^ 2)) + 1) * (column p h : ZMod (p ^ 2)) * hz
      · simp [show ¬k ≤ h by omega]

private noncomputable def invariant (f : R[X]) : R[X] :=
  (X - 1) * (8 * f * E (E f) - 4 * E f ^ 2) + 8 * f * E f - 3 * f ^ 2

private lemma invariant_derivative (f : R[X])
    (ho : 4 * (1 - X) * E (E (E f)) = 12 * E (E f) - 11 * E f + 3 * f) :
    2 * X * derivative (invariant f) = 0 := by
  have h (g : R[X]) : 2 * X * derivative g = E g - g := by rw [E]; ring
  simp only [invariant, derivative_sub, derivative_add, derivative_mul, derivative_pow,
    derivative_ofNat, derivative_X, derivative_one, sub_zero, zero_mul, zero_add,
    Nat.reduceSub, Nat.cast_ofNat, map_ofNat, pow_one, one_mul]
  linear_combination -2 * f * ho +
    ((X - 1) * (8 * E (E f)) + 8 * E f - 6 * f) * h f +
    (8 * f - (X - 1) * 8 * E f) * h (E f) + (X - 1) * 8 * f * h (E (E f))

private lemma degree_E (f : R[X]) : (E f).natDegree ≤ f.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_E, coeff_eq_zero_of_natDegree_lt hi, mul_zero]

-- The derivative kills every interior coefficient. At the two ends the coefficients
-- vanish because the constant column is p and the Euler multiplier at h is 2h + 1 = p.
private lemma invariant_zero {p h : ℕ} [Fact p.Prime] (hp : p = 2 * h + 1) (h₂ : 2 < p) :
    invariant (block (ZMod (p ^ 2)) p h) = 0 := by
  let R := ZMod (p ^ 2)
  let f := block R p h
  have hd : f.natDegree ≤ h := natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by
    simp [f, block_coeff, not_le_of_gt hi])
  have hd₁ := (degree_E f).trans hd
  have hd₂ := (degree_E (E f)).trans hd₁
  let G := 8 * f * E (E f) - 4 * E f ^ 2
  have hG : G.natDegree ≤ 2 * h := by
    dsimp [G]; compute_degree; omega
  have hGtop : G.coeff (2 * h) = 0 := by
    have hz := half_square hp
    dsimp [G]
    rw [show 2 * h = h + h by omega, mul_assoc, ← C_ofNat (R := R) 8,
      ← C_ofNat (R := R) 4, coeff_C_mul, coeff_C_mul, pow_two (E f),
      coeff_mul_add_eq_of_natDegree_le hd hd₂, coeff_mul_add_eq_of_natDegree_le hd₁ hd₁,
      coeff_E, coeff_E]
    linear_combination 4 * f.coeff h ^ 2 * hz
  have hJ : invariant f = X * G - G + 8 * (f * E f) - 3 * f ^ 2 := by
    dsimp only [invariant, G]; ring
  have bound : (invariant f).natDegree ≤ p := by
    rw [hJ]; compute_degree; omega
  have hb : (8 * (f * E f) - 3 * f ^ 2).natDegree ≤ 2 * h := by compute_degree; omega
  have hp0 := (Fact.out : p.Prime).pos
  have zero0 : (invariant f).coeff 0 = 0 := by
    simp only [invariant, coeff_sub, coeff_add, mul_coeff_zero, coeff_X_zero,
      AddMonoidAlgebra.coeff_one_zero,
      coeff_ofNat_zero, coeff_E, Nat.cast_zero, mul_zero, zero_add, one_mul, pow_two, f,
      block_coeff, zero_le, ite_true, column, Nat.centralBinom_zero, Nat.add_zero,
      Nat.choose_one_right]
    have hz : (p : R) ^ 2 = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
    linear_combination hz
  have hpcoeff : (invariant f).coeff p = 0 := by
    rw [show invariant f = X * G - G + (8 * (f * E f) - 3 * f ^ 2) by rw [hJ]; ring,
      coeff_add, coeff_sub, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hb (by omega : 2*h < p)),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hG (by omega : 2*h < p)),
      sub_zero, add_zero]
    exact (congrArg (fun i : ℕ => (X * G).coeff i) hp).trans ((coeff_X_mul G _).trans hGtop)
  have hdiff := invariant_derivative f (block_ode hp)
  ext i
  rw [coeff_zero]
  rcases lt_trichotomy i p with hl | rfl | hg
  · cases i with
    | zero => exact zero0
    | succ k =>
      have hz := congrArg (fun g : R[X] => g.coeff (k + 1)) hdiff
      simp only [mul_assoc, ← C_ofNat (R := R) 2, coeff_C_mul, coeff_X_mul, coeff_derivative,
        coeff_zero] at hz
      have hu := small_unit (p := p) (n := 2) (by decide) h₂
      have hv := small_unit (p := p) (n := k + 1) (by omega) hl
      apply (hu.mul hv).mul_left_cancel
      push_cast
      linear_combination hz
  · exact hpcoeff
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt bound hg)

private lemma taylor_E (a : R) (f : R[X]) (n : ℕ) :
    (taylor a (E f)).coeff n = (2 * n + 1) * (taylor a f).coeff n +
      2 * a * (n + 1) * (taylor a f).coeff (n + 1) := by
  have he : taylor a (E f) = 2 * X * derivative (taylor a f) + taylor a f +
      C (2 * a) * derivative (taylor a f) := by
    have two : taylor a (2 : R[X]) = 2 := by rw [← C_ofNat (R := R) 2, taylor_C]
    simp [E, taylor_mul, taylor_X, ← taylor_derivative, two, map_ofNat]; ring
  rw [he, coeff_add, coeff_C_mul, coeff_derivative, ← E, coeff_E]
  ring

-- At an ordinary point, three vanishing initial values force every Taylor coefficient
-- to vanish up to the degree bound, which lies below the characteristic.
private lemma ordinary_point {K : Type*} [Field K] {p h : ℕ} [Fact p.Prime] [CharP K p]
    (hp : h < p) (a : K) (ha : a ≠ 0) (ha₁ : 1 - a ≠ 0) (h₂ : (2 : K) ≠ 0)
    (f : K[X]) (hd : f.natDegree ≤ h) (hf : f ≠ 0)
    (ho : 4 * (1 - X) * E (E (E f)) = 12 * E (E f) - 11 * E f + 3 * f)
    (h₀ : f.eval a = 0) (h₁ : (E f).eval a = 0) : (E (E f)).eval a ≠ 0 := by
  intro h₂f
  let F (g : K[X]) := taylor a g
  let g := E (E (E f))
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by norm_num]; exact pow_ne_zero _ h₂
  have he : C (4 * (1 - a)) * F g - C 4 * (X * F g) =
      C 12 * F (E (E f)) - C 11 * F (E f) + C 3 * F f := by
    have h := congrArg (taylor a) ho
    have tc (n : ℕ) : taylor a (n : K[X]) = n := by rw [← C_eq_natCast, taylor_C]
    simp only [taylor_mul, map_sub, map_add, taylor_X, taylor_one, map_one] at h
    rw [show taylor a (4 : K[X]) = 4 from tc 4, show taylor a (12 : K[X]) = 12 from tc 12,
      show taylor a (11 : K[X]) = 11 from tc 11, show taylor a (3 : K[X]) = 3 from tc 3] at h
    dsimp only [F, g]
    simp only [map_mul, map_sub, map_one, map_ofNat]
    linear_combination h
  have step (u : K[X]) {n : ℕ} (hn : n + 1 < p) (hu : (F u).coeff n = 0)
      (hv : (F (E u)).coeff n = 0) : (F u).coeff (n + 1) = 0 := by
    have hl := taylor_E a u n
    change (F (E u)).coeff n = _ * (F u).coeff n + _ * (F u).coeff (n + 1) at hl
    rw [hu, hv, mul_zero, zero_add] at hl
    have hn0 : (n + 1 : K) ≠ 0 := by
      rw [← Nat.cast_add_one, Ne, CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hn
    exact (mul_eq_zero.mp hl.symm).resolve_left (mul_ne_zero (mul_ne_zero h₂ ha) hn0)
  have vanish (i : ℕ) (hi : i ≤ h) :
      (F f).coeff i = 0 ∧ (F (E f)).coeff i = 0 ∧
      (F (E (E f))).coeff i = 0 ∧ (F g).coeff i = 0 := by
    induction i with
    | zero =>
      have eg := congrArg (fun u : K[X] => u.coeff 0) he
      simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul_zero, F, taylor_coeff_zero,
        h₀, h₁, h₂f, mul_zero, sub_zero, add_zero] at eg
      exact ⟨by simpa [F], by simpa [F], by simpa [F],
        by simpa [F] using (mul_eq_zero.mp eg).resolve_left (mul_ne_zero h4 ha₁)⟩
    | succ i ih =>
      obtain ⟨u,v,w,s⟩ := ih (by omega)
      have u' := step f (by omega : i + 1 < p) u v
      have v' := step (E f) (by omega : i + 1 < p) v w
      have w' := step (E (E f)) (by omega : i + 1 < p) w s
      have eg := congrArg (fun z : K[X] => z.coeff (i + 1)) he
      simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, s, u', v', w', mul_zero,
        sub_zero, add_zero] at eg
      exact ⟨u', v', w', (mul_eq_zero.mp eg).resolve_left (mul_ne_zero h4 ha₁)⟩
  apply hf
  have hF : F f = 0 := by
    ext i
    rw [coeff_zero]
    by_cases hi : i ≤ h
    · exact (vanish i hi).1
    · apply coeff_eq_zero_of_natDegree_lt
      simpa [F] using (lt_of_le_of_lt hd (lt_of_not_ge hi))
  have hh := congrArg (taylor (-a)) hF
  simpa [F, taylor_taylor] using hh

end DifferentialEquation

-- At −4 the invariant first forces the Euler derivative to vanish modulo p. The second
-- Euler derivative is a unit, so the same identity then kills the original value modulo p².
private lemma lift_block {p h : ℕ} [Fact p.Prime] (hp : p = 2 * h + 1) (hlarge : 5 < p)
    (hmod : (∑ n ∈ range p, (a n : ZMod p)) = 0) :
    (block (ZMod (p ^ 2)) p h).eval (-4) = 0 := by
  let R := ZMod (p ^ 2)
  let σ := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  let f := block R p h
  let F := f.map σ
  let x : R := -4
  let u := f.eval x
  let v := (E f).eval x
  let w := (E (E f)).eval x
  have mE (g : R[X]) : (E g).map σ = E (g.map σ) := by simp [E, derivative_map]
  have hmap (g : R[X]) : (g.map σ).eval (-4) = σ (g.eval x) := by
    simpa only [x, map_neg, map_ofNat] using eval_map_apply (p := g) σ x
  have hu : σ u = 0 := by
    dsimp [u, f, x]
    rw [block_eval hp]
    simpa only [map_sum, map_intCast] using hmod
  have inv := congrArg (eval x) (invariant_zero hp (by omega))
  change (invariant f).eval x = (0 : R[X]).eval x at inv
  simp only [invariant, eval_sub, eval_add, eval_mul, eval_X, eval_one, eval_pow, eval_ofNat,
    eval_zero] at inv
  change (-4 - 1) * (8 * u * w - 4 * v ^ 2) + 8 * u * v - 3 * u ^ 2 = 0 at inv
  have hsmall (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hn hlt
  have h4 : (4 : ZMod p) ≠ 0 := hsmall 4 (by decide) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := hsmall 5 (by decide) hlarge
  have hv : σ v = 0 := by
    have hi := congrArg σ inv
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, map_one, hu, mul_zero,
      zero_mul, map_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero] at hi
    apply (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
    apply mul_left_cancel₀ (mul_ne_zero h5 h4)
    linear_combination hi
  have hF : F ≠ 0 := by
    intro e
    have ez := congrArg (fun g : (ZMod p)[X] => g.coeff h) e
    have eqn : p + 2 * h = 4 * h + 1 := by omega
    simp only [F, f, coeff_map, block_coeff, le_refl, ite_true, column, eqn, Nat.choose_self,
      mul_one, Nat.cast_pow, map_pow, map_natCast, coeff_zero] at ez
    rw [half_row (K := ZMod p) hp (by omega : h < p), Nat.choose_self, Nat.cast_one, mul_one] at ez
    exact pow_ne_zero _ (pow_ne_zero h (neg_ne_zero.mpr h4)) ez
  have odeF : 4 * (1 - X) * E (E (E F)) = 12 * E (E F) - 11 * E F + 3 * F := by
    have ho := congrArg (fun g : R[X] => g.map σ) (block_ode hp)
    simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, map_X,
      Polynomial.map_add, Polynomial.map_ofNat, mE, F, f] using ho
  have hw : σ w ≠ 0 := by
    have hd : F.natDegree ≤ h := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      simp [F, f, coeff_map, block_coeff, not_le_of_gt hn]
    have h₀ : F.eval (-4) = 0 := (hmap f).trans hu
    have h₁ : (E F).eval (-4) = 0 := by rw [← mE, hmap]; exact hv
    have hn := ordinary_point (by omega : h < p) (-4 : ZMod p) (neg_ne_zero.mpr h4)
      (by simpa only [show (1 - (-4) : ZMod p) = 5 by ring] using h5)
      (hsmall 2 (by decide) (by omega)) F hd hF odeF h₀ h₁
    rwa [← mE, ← mE, hmap] at hn
  have valcast (t : R) : (t.val : ZMod p) = σ t := by
    rw [← map_natCast σ, ZMod.natCast_zmod_val]
  have unitw : IsUnit w := by
    have hc : ¬p ∣ w.val := by rwa [← ZMod.natCast_eq_zero_iff, valcast]
    have hunit := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime)
      (by decide : 0 < 2)).mpr hc
    simpa only [ZMod.natCast_zmod_val] using hunit
  have ker (t : R) (ht : σ t = 0) : ∃ c : R, t = p * c := by
    obtain ⟨q,hq⟩ := (ZMod.natCast_eq_zero_iff ..).mp ((valcast t).trans ht)
    exact ⟨q, by rw [← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]⟩
  obtain ⟨b,hb⟩ := ker u hu
  obtain ⟨c,hc⟩ := ker v hv
  have sq : (p : R) ^ 2 = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have huu : u ^ 2 = 0 := by rw [hb, mul_pow, sq, zero_mul]
  have hvv : v ^ 2 = 0 := by rw [hc, mul_pow, sq, zero_mul]
  have huv : u * v = 0 := by rw [hb, hc, mul_mul_mul_comm, ← pow_two, sq, zero_mul]
  have htwo := small_unit (p := p) (n := 2) (by decide) (by omega)
  have hfiv := small_unit (p := p) (n := 5) (by decide) hlarge
  change u = 0
  apply (((htwo.pow 3).mul hfiv).mul unitw).mul_left_cancel
  change ((2 : R) ^ 3 * 5 * w) * u = _ * 0
  linear_combination -inv + 20 * hvv + 8 * huv - 3 * huu

/-- Zhi-Wei Sun, July 1, 2010. Source clause 3: for every prime p ≡ 11, 13, 17 or 19 (mod 20),
∑_{k<p} a(k) ≡ 0 (mod p²).

Moved from `OpenConjectures/NumberTheory/OeisA179524`. -/
public theorem inertResidueCongruence_holds : inertResidueCongruence := by
  intro p hp hres
  let hpFact : Fact p.Prime := ⟨hp⟩
  have hr : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19 := by
    unfold Int.ModEq at hres
    omega
  have hlarge : 5 < p := by rcases hr with hr | hr | hr | hr <;> omega
  obtain ⟨h,hh⟩ := hp.odd_of_ne_two (by omega)
  have hz := lift_block hh hlarge (inert_block_mod_prime hh hr)
  rw [block_eval hh] at hz
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  simpa only [Int.cast_sum, Int.cast_zero] using hz

end MathlibExt.NumberTheory.OeisA179524Wanted
