/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ConsecutivePowerfulTripletsNotCubeSubOneEqPrimeSqMulCubeAndCubeAddOne
import MathlibExt.NumberTheory.FLT.FourDifference
import MathlibExt.NumberTheory.GaussianIntPrimeBasics
import MathlibExt.NumberTheory.NagellLjunggrenCubeNoSolution
import MathlibExt.NumberTheory.NagellLjunggrenFiveCube
import MathlibExt.NumberTheory.PrimePairPowSubPowEqSq

/-!
# The Nagell–Ljunggren equation under classical conditions on the exponents

`MetaMathlibExt.nagell_ljunggren_solutions` lists the solutions of
`(xⁿ - 1)/(x - 1) = y^q` in natural numbers `x, y ≥ 2`, `n ≥ 3`, `q ≥ 2` when `q = 2`, or
`3 ∣ n`, or `4 ∣ n`, or `q = 3` and `n ≢ 5 (mod 6)`.
-/

namespace MetaMathlibExt

namespace NagellLjunggrenSolutions

open Finset

/-! ### Geometric sums -/

/-- The geometric sum `1 + x + ⋯ + x ^ (n - 1)`. -/
private abbrev S (x n : ℕ) : ℕ := ∑ i ∈ range n, x ^ i

private theorem S_mul (x a b : ℕ) : S x (a * b) = S x a * S (x ^ a) b := by
  induction b with
  | zero => simp [S]
  | succ b ih =>
    simp only [S] at ih ⊢
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add, ← pow_mul]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add, mul_comm]

private theorem S_two (X : ℕ) : S X 2 = 1 + X := by
  simp [S, Finset.sum_range_succ]

private theorem S_three (X : ℕ) : S X 3 = 1 + X + X ^ 2 := by
  simp [S, Finset.sum_range_succ]

private theorem S_modEq {X : ℕ} (hX : 1 ≤ X) (b : ℕ) : S X b ≡ b [MOD X - 1] := by
  induction b with
  | zero => exact Nat.ModEq.refl 0
  | succ b ih =>
    simp only [S, Finset.sum_range_succ] at ih ⊢
    have h := (Nat.modEq_sub hX).pow b
    rw [one_pow] at h
    exact ih.add h

/-- A common divisor of `S x a` and `S (x ^ a) b` divides `b`. -/
private theorem gcd_S_dvd {x : ℕ} (hx : 1 ≤ x) (a b : ℕ) : Nat.gcd (S x a) (S (x ^ a) b) ∣ b := by
  have hX : 1 ≤ x ^ a := Nat.one_le_pow _ _ hx
  have hdX : Nat.gcd (S x a) (S (x ^ a) b) ∣ x ^ a - 1 :=
    (Nat.gcd_dvd_left _ _).trans ⟨x - 1, (geom_sum_mul_of_one_le hx a).symm⟩
  have hmod := (S_modEq hX b).of_dvd hdX
  have h0 : S (x ^ a) b ≡ 0 [MOD Nat.gcd (S x a) (S (x ^ a) b)] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right _ _)
  exact Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans h0)

private theorem odd_S {x m : ℕ} (hm : Odd m) : Odd (S x m) := by
  obtain ⟨k, rfl⟩ := hm
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring]
    simp only [S, Finset.sum_range_succ] at ih ⊢
    rw [add_assoc]
    refine ih.add_even ?_
    rw [show x ^ (2 * k + 1 + 1) = x ^ (2 * k + 1) * x by ring, ← mul_one_add]
    rcases Nat.even_or_odd x with he | ho
    · exact (Nat.even_pow.mpr ⟨he, by omega⟩).mul_right _
    · exact (odd_one.add_odd ho).mul_left _

private theorem one_add_le_S (x : ℕ) {n : ℕ} (hn : 2 ≤ n) : 1 + x ≤ S x n := by
  rw [← S_two]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hn)

/-! ### Splitting a power into coprime factors -/

private theorem eq_pow_of_mul_eq_pow_of_coprime {A B Y p : ℕ} (h : Nat.Coprime A B)
    (he : A * B = Y ^ p) : ∃ W, B = W ^ p :=
  exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h.symm) (by rw [mul_comm]; exact he)

/-- If `A * B` is a `p`-th power, `gcd A B` divides the prime `ℓ` and `ℓ ^ 2 ∤ B`, then `B` is
a `p`-th power or `ℓ` times a `p`-th power. -/
private theorem pow_or_prime_mul_pow {A B Y p ℓ : ℕ} (hℓ : ℓ.Prime) (hgcd : Nat.gcd A B ∣ ℓ)
    (hB : ¬ ℓ ^ 2 ∣ B) (he : A * B = Y ^ p) : (∃ W, B = W ^ p) ∨ ∃ W, B = ℓ * W ^ p := by
  by_cases hℓB : ℓ ∣ B
  · obtain ⟨B', rfl⟩ := hℓB
    have hB' : ¬ ℓ ∣ B' := fun hd => hB (by rw [pow_two]; exact Nat.mul_dvd_mul_left ℓ hd)
    have hcop : Nat.Coprime (ℓ * A) B' := by
      refine Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hB') ?_
      have h1 : Nat.gcd A B' ∣ ℓ :=
        (Nat.gcd_dvd_gcd_of_dvd_right A (Dvd.intro_left ℓ rfl)).trans hgcd
      rcases (Nat.dvd_prime hℓ).mp h1 with h | h
      · exact h
      · exact absurd (h ▸ Nat.gcd_dvd_right A B') hB'
    obtain ⟨W, hW⟩ := eq_pow_of_mul_eq_pow_of_coprime hcop (by rw [← he]; ring)
    exact Or.inr ⟨W, by rw [hW]⟩
  · left
    have hcop : Nat.Coprime A B := by
      rcases (Nat.dvd_prime hℓ).mp hgcd with h | h
      · exact h
      · exact absurd (h ▸ Nat.gcd_dvd_right A B) hℓB
    exact eq_pow_of_mul_eq_pow_of_coprime hcop he

/-- If two coprime natural numbers multiply to twice a `k`-th power, one of them is a `k`-th
power and the other twice a `k`-th power. -/
private theorem split_two_mul_pow {α β a k : ℕ} (hcop : Nat.Coprime α β)
    (h : α * β = 2 * a ^ k) :
    (∃ r t, α = r ^ k ∧ β = 2 * t ^ k) ∨ ∃ r t, α = 2 * r ^ k ∧ β = t ^ k := by
  rcases (Nat.Prime.dvd_mul Nat.prime_two).mp ⟨a ^ k, h⟩ with ⟨α', rfl⟩ | ⟨β', rfl⟩
  · right
    have he : α' * β = a ^ k := mul_left_cancel₀ two_ne_zero (by rw [← mul_assoc]; exact h)
    have hc : Nat.Coprime α' β := Nat.Coprime.coprime_mul_left hcop
    obtain ⟨t, ht⟩ := eq_pow_of_mul_eq_pow_of_coprime hc he
    obtain ⟨r, hr⟩ := eq_pow_of_mul_eq_pow_of_coprime hc.symm (by rw [mul_comm]; exact he)
    exact ⟨r, t, by rw [hr], ht⟩
  · left
    have he : α * β' = a ^ k :=
      mul_left_cancel₀ two_ne_zero (by rw [← h]; ring)
    have hc : Nat.Coprime α β' := Nat.Coprime.coprime_mul_left_right hcop
    obtain ⟨t, ht⟩ := eq_pow_of_mul_eq_pow_of_coprime hc he
    obtain ⟨r, hr⟩ := eq_pow_of_mul_eq_pow_of_coprime hc.symm (by rw [mul_comm]; exact he)
    exact ⟨r, t, hr, by rw [ht]⟩

/-! ### Residues -/

private theorem not_four_dvd_one_add_sq (X : ℕ) : ¬ 2 ^ 2 ∣ 1 + X ^ 2 := by
  intro h
  have h' : ((1 + X ^ 2 : ℕ) : ZMod 4) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (by simpa using h)
  push_cast at h'
  generalize (X : ZMod 4) = Z at h'
  revert Z; decide

private theorem not_nine_dvd_one_add_add_sq (X : ℕ) : ¬ 3 ^ 2 ∣ 1 + X + X ^ 2 := by
  intro h
  have h' : ((1 + X + X ^ 2 : ℕ) : ZMod 9) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (by simpa using h)
  push_cast at h'
  generalize (X : ZMod 9) = Z at h'
  revert Z; decide

/-- For odd `m`, the factors `S x m` and `1 + x ^ m` of `S x (2 m)` are coprime. -/
private theorem coprime_S_one_add_pow {x m : ℕ} (hx : 1 ≤ x) (hm : Odd m) :
    Nat.Coprime (S x m) (1 + x ^ m) := by
  have hg := gcd_S_dvd hx m 2
  rw [S_two] at hg
  rcases (Nat.dvd_prime Nat.prime_two).mp hg with hg | hg
  · exact hg
  · exfalso
    have h2 : 2 ∣ S x m := hg ▸ Nat.gcd_dvd_left _ _
    exact (Nat.not_even_iff_odd.mpr (odd_S hm)) (even_iff_two_dvd.mpr h2)

/-! ### Small perfect powers -/

private theorem eq_of_pow_eq_seven {y r : ℕ} (h : y ^ r = 7) : y = 7 ∧ r = 1 :=
  (Nat.Prime.pow_eq_iff (p := 7) (by norm_num)).mp h

/-- A perfect power `y ^ r = c` with `2 ≤ r` has `y ^ 2 ≤ c` and `r < c`. -/
private theorem pow_bounds {y r c : ℕ} (h : y ^ r = c) (hr : 2 ≤ r) (hc : 2 ≤ c) :
    2 ≤ y ∧ y ^ 2 ≤ c ∧ r < c := by
  have hy : 2 ≤ y := by
    rcases Nat.lt_or_ge y 2 with hy | hy
    · interval_cases y <;> simp [zero_pow (show r ≠ 0 by omega)] at h <;> omega
    · exact hy
  refine ⟨hy, h ▸ Nat.pow_le_pow_right (by omega) hr, ?_⟩
  calc r < 2 ^ r := Nat.lt_two_pow_self
    _ ≤ y ^ r := Nat.pow_le_pow_left hy r
    _ = c := h

private theorem eq_of_pow_eq_eighteen {y r : ℕ} (h : y ^ r = 18) : y = 18 ∧ r = 1 := by
  rcases Nat.lt_or_ge r 2 with hr | hr
  · interval_cases r <;> simp_all
  · obtain ⟨hy, hy2, hr'⟩ := pow_bounds h hr (by norm_num)
    have : y ≤ 4 := by nlinarith
    interval_cases y <;> interval_cases r <;> simp_all

private theorem eq_of_pow_eq_twenty {y r : ℕ} (h : y ^ r = 20) : y = 20 ∧ r = 1 := by
  rcases Nat.lt_or_ge r 2 with hr | hr
  · interval_cases r <;> simp_all
  · obtain ⟨hy, hy2, hr'⟩ := pow_bounds h hr (by norm_num)
    have : y ≤ 4 := by nlinarith
    interval_cases y <;> interval_cases r <;> simp_all

/-! ### Quartic equations -/

/-- `a ^ 4 - 2 b ^ 2 = 1` forces `b = 0`. -/
private theorem quartic_sub_two_sq {a b : ℤ} (h : a ^ 4 - 2 * b ^ 2 = 1) : b = 0 := by
  obtain ⟨t, rfl⟩ : Odd a := by
    rcases Int.even_or_odd a with ⟨k, rfl⟩ | ho
    · exfalso
      have : (2 : ℤ) ∣ 1 := ⟨8 * k ^ 4 - b ^ 2, by linear_combination -h⟩
      norm_num at this
    · exact ho
  have hb : b ^ 2 = 4 * (t * (t + 1) * (2 * t ^ 2 + 2 * t + 1)) :=
    mul_left_cancel₀ (two_ne_zero (α := ℤ)) (by linear_combination -h)
  obtain ⟨c, rfl⟩ : Even b := by
    rw [← Int.even_pow' two_ne_zero, hb]
    exact even_iff_two_dvd.mpr ⟨2 * (t * (t + 1) * (2 * t ^ 2 + 2 * t + 1)), by ring⟩
  have hc : t * (t + 1) * (2 * t ^ 2 + 2 * t + 1) = c ^ 2 := by
    have : 4 * c ^ 2 = 4 * (t * (t + 1) * (2 * t ^ 2 + 2 * t + 1)) := by rw [← hb]; ring
    linarith
  have hcop : IsCoprime (t * (t + 1)) (2 * t ^ 2 + 2 * t + 1) := ⟨-2, 1, by ring⟩
  have htt : t * (t + 1) = 0 := by
    obtain ⟨d, hd | hd⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hcop) hc
    · have hmul : (2 * t + 1 - 2 * d) * (2 * t + 1 + 2 * d) = 1 := by linear_combination 4 * hd
      have hd0 : d = 0 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      rw [hd, hd0]; ring
    · have h0 : 0 ≤ t * (t + 1) := by rcases le_or_gt 0 t with ht | ht <;> nlinarith
      nlinarith [sq_nonneg d]
  have hc0 : c ^ 2 = 0 := by rw [← hc, htt]; ring
  have : c = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hc0
  omega

/-- `a ^ 4 + 1 = 2 b ^ 2` forces `a ^ 2 = 1`. -/
private theorem quartic_add_one {a b : ℤ} (h : a ^ 4 + 1 = 2 * b ^ 2) : a ^ 2 = 1 := by
  have hA : a ^ 4 = |a| ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  rw [hA, ← sq_abs b] at h
  rw [← sq_abs]
  have ha0 : 0 ≤ |a| := abs_nonneg a
  have hb0 : 0 ≤ |b| := abs_nonneg b
  generalize |a| = A at h ha0 ⊢
  generalize |b| = B at h hb0
  by_contra hne
  have hA2 : 2 ≤ A := by
    rcases lt_trichotomy A 1 with hlt | heq | hgt
    · obtain rfl : A = 0 := by omega
      have : (2 : ℤ) ∣ 1 := ⟨B ^ 2, by linarith⟩
      norm_num at this
    · exact absurd (by rw [heq]; norm_num) hne
    · omega
  have hA4 : (16 : ℤ) ≤ A ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) hA2 4
    norm_num at this; linarith
  have hB2 : 2 ≤ B := by nlinarith
  exact Int.not_pow_four_sub_pow_four_eq_sq (by omega : 0 < B) (by omega : 0 < A)
    (by nlinarith : 0 < B ^ 2 - 1) (by linear_combination -h)

/-- `Z ^ 2 = 8 a ^ 4 + 1` in natural numbers forces `a ≤ 1`. -/
private theorem eight_quartic {Z a : ℕ} (h : Z ^ 2 = 8 * a ^ 4 + 1) : a = 0 ∨ a = 1 := by
  obtain ⟨w, rfl⟩ : Odd Z := by
    rcases Nat.even_or_odd Z with ⟨k, rfl⟩ | ho
    · exfalso
      have : (k + k) ^ 2 = 2 * (2 * k ^ 2) := by ring
      omega
    · exact ho
  have hw : w * (w + 1) = 2 * a ^ 4 := by
    have : 4 * (w * (w + 1)) = 4 * (2 * a ^ 4) := by
      have : (2 * w + 1) ^ 2 = 4 * (w * (w + 1)) + 1 := by ring
      omega
    omega
  rcases split_two_mul_pow (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right w)) hw with
    ⟨r, t, hr, ht⟩ | ⟨r, t, hr, ht⟩
  · -- `r ^ 4 + 1 = 2 (t ^ 2) ^ 2`
    have hq := quartic_add_one (a := (r : ℤ)) (b := ((t ^ 2 : ℕ) : ℤ)) (by
      have : r ^ 4 + 1 = 2 * (t ^ 2) ^ 2 := by rw [← hr, ← pow_mul]; simpa using ht
      exact_mod_cast this)
    have hr1 : r = 1 := by
      have : r ^ 2 = 1 := by exact_mod_cast hq
      simpa using this
    subst hr1
    right
    have : a ^ 4 = 1 := by
      rw [one_pow] at hr
      subst hr
      omega
    simpa using this
  · -- `t ^ 4 - 2 (r ^ 2) ^ 2 = 1`
    have hq := quartic_sub_two_sq (a := (t : ℤ)) (b := ((r ^ 2 : ℕ) : ℤ)) (by
      have h' : t ^ 4 = 2 * (r ^ 2) ^ 2 + 1 := by rw [← ht, hr]; ring
      have h'' : ((t ^ 4 : ℕ) : ℤ) = ((2 * (r ^ 2) ^ 2 + 1 : ℕ) : ℤ) := by rw [h']
      push_cast at h'' ⊢
      linarith)
    have hr0 : r = 0 := by
      have : r ^ 2 = 0 := by exact_mod_cast hq
      simpa using this
    subst hr0
    left
    rw [zero_pow (by decide : 4 ≠ 0), mul_zero] at hr
    subst hr
    have : a ^ 4 = 0 := by omega
    simpa using this

private theorem eight_quartic_int {Z a : ℤ} (hZ : 0 ≤ Z) (h : Z ^ 2 = 8 * a ^ 4 + 1) :
    a ^ 2 = 0 ∨ a ^ 2 = 1 := by
  lift Z to ℕ using hZ
  have ha : a ^ 4 = ((a.natAbs ^ 4 : ℕ) : ℤ) := by
    rw [Nat.cast_pow, Int.natCast_natAbs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul,
      sq_abs]
  rw [ha] at h
  have h' : Z ^ 2 = 8 * a.natAbs ^ 4 + 1 := by exact_mod_cast h
  rw [← Int.natAbs_sq]
  rcases eight_quartic h' with h0 | h1
  · left; rw [h0]; norm_num
  · right; rw [h1]; norm_num

private theorem not_sq_add_one_eq_eight_mul {c a : ℤ} (h : c ^ 2 + 1 = 8 * a ^ 4) : False := by
  have h8 := congrArg (fun z : ℤ => (z : ZMod 8)) h
  push_cast at h8
  rw [show (8 : ZMod 8) = 0 from rfl, zero_mul] at h8
  generalize (c : ZMod 8) = C at h8
  revert C; decide

/-- The case of `pell_pair` where `u = 2 v` is even. -/
private theorem pell_pair_even {v s : ℤ} (hv : 1 ≤ v) (hs0 : 0 < s)
    (hU : (2 * v) ^ 2 * (2 * v) ^ 2 + ((2 * v) ^ 2 - 1) * ((2 * v) ^ 2 - 1) = s * s) :
    v ^ 2 = 1 := by
  have hcop : Int.gcd ((2 * v) ^ 2 - 1) ((2 * v) ^ 2) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp ⟨-1, 1, by ring⟩
  have ht : PythagoreanTriple ((2 * v) ^ 2 - 1) ((2 * v) ^ 2) s := by
    unfold PythagoreanTriple; linear_combination hU
  have hpar : ((2 * v) ^ 2 - 1) % 2 = 1 := by
    rw [show (2 * v) ^ 2 - 1 = 2 * (2 * v ^ 2 - 1) + 1 by ring]; omega
  obtain ⟨m, n, hm1, hm2, -, hmn, hpar', hm0⟩ := ht.coprime_classification' hcop hpar hs0
  have hmn2 : 2 * v ^ 2 = m * n := by
    have : 2 * (2 * v ^ 2) = 2 * (m * n) := by linear_combination hm2
    exact mul_left_cancel₀ two_ne_zero this
  have hv2 : 1 ≤ v ^ 2 := by nlinarith
  have hm_pos : 0 < m := by
    rcases hm0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hmn2; linarith
  have hn_pos : 0 < n := by
    by_contra hn
    push Not at hn
    have : m * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm_pos.le hn
    linarith
  have hmn' : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hmn
  rcases hpar' with ⟨hme, -⟩ | ⟨-, hne⟩
  · -- `m = 2 m₁`, `n` odd
    obtain ⟨m₁, rfl⟩ : ∃ m₁, m = 2 * m₁ := ⟨m / 2, by omega⟩
    have hV' : m₁ * n = v ^ 2 := by
      have : 2 * (m₁ * n) = 2 * v ^ 2 := by linear_combination -hmn2
      exact mul_left_cancel₀ two_ne_zero this
    have hc₁ : IsCoprime m₁ n := hmn'.of_mul_left_right
    obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc₁) hV'
    swap
    · linarith [sq_nonneg a]
    obtain ⟨b, hb | hb⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc₁.symm)
      (by rw [mul_comm]; exact hV')
    swap
    · linarith [sq_nonneg b]
    subst ha hb
    have hZ : (b ^ 2 + 2 * a ^ 2) ^ 2 = 8 * a ^ 4 + 1 := by linear_combination hm1 + 4 * hV'
    rcases eight_quartic_int (by positivity) hZ with ha0 | ha1
    · rw [ha0] at hm_pos; linarith
    · have h9 : (b ^ 2 + 2 * a ^ 2) ^ 2 = 3 ^ 2 := by
        rw [hZ, show a ^ 4 = (a ^ 2) ^ 2 by ring, ha1]; norm_num
      have h3 : b ^ 2 + 2 * a ^ 2 = 3 := (pow_left_inj₀ (by positivity) (by norm_num)
        two_ne_zero).mp h9
      rw [← hV', ha1]
      linarith
  · -- `m` odd, `n = 2 n₁`
    obtain ⟨n₁, rfl⟩ : ∃ n₁, n = 2 * n₁ := ⟨n / 2, by omega⟩
    have hV' : m * n₁ = v ^ 2 := by
      have : 2 * (m * n₁) = 2 * v ^ 2 := by linear_combination -hmn2
      exact mul_left_cancel₀ two_ne_zero this
    have hc₁ : IsCoprime m n₁ := hmn'.of_mul_right_right
    obtain ⟨b, hb | hb⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc₁) hV'
    swap
    · linarith [sq_nonneg b]
    obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc₁.symm)
      (by rw [mul_comm]; exact hV')
    swap
    · linarith [sq_nonneg a]
    subst ha hb
    exact (not_sq_add_one_eq_eight_mul (c := b ^ 2 - 2 * a ^ 2) (a := a)
      (by linear_combination -hm1 - 4 * hV')).elim

/-- The case of `pell_pair` where `u` is odd. -/
private theorem pell_pair_odd {U s : ℤ} (hs0 : 0 < s) (hodd : U % 2 = 1)
    (hU : U ^ 2 * U ^ 2 + (U ^ 2 - 1) * (U ^ 2 - 1) = s * s) : U ^ 2 = 1 := by
  have hcop : Int.gcd (U ^ 2) (U ^ 2 - 1) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -1, by ring⟩
  have ht : PythagoreanTriple (U ^ 2) (U ^ 2 - 1) s := by
    unfold PythagoreanTriple; linear_combination hU
  have hpar : U ^ 2 % 2 = 1 := by
    obtain ⟨k, hk⟩ : ∃ k, U = 2 * k + 1 := ⟨U / 2, by omega⟩
    rw [hk, show (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 by ring]; omega
  obtain ⟨m, n, hm1, hm2, -, hmn, hpar', -⟩ := ht.coprime_classification' hcop hpar hs0
  obtain ⟨α, β, hαβ⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hmn
  obtain ⟨k, hk⟩ : ∃ k, m - n = 2 * k + 1 := ⟨(m - n) / 2, by omega⟩
  have hc : IsCoprime (m - n) (m + n) :=
    ⟨1 - k * (α - β), -k * (α + β), by linear_combination hk - 2 * k * hαβ⟩
  obtain ⟨d, hd | hd⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc)
    (show (m - n) * (m + n) = U ^ 2 by linear_combination -hm1)
  all_goals
    have hn0 := quartic_sub_two_sq (a := d) (b := n) (by
      have : (m - n) ^ 2 = d ^ 4 := by rw [hd]; ring
      linear_combination hm2 - hm1 - this)
    subst hn0
    linear_combination hm2

/-- If `X + 1` and `X ^ 2 + 1` are both twice squares, then `X = 1` or `X = 7`. -/
private theorem pell_pair {X u s : ℕ} (hu : X + 1 = 2 * u ^ 2) (hs : X ^ 2 + 1 = 2 * s ^ 2) :
    X = 1 ∨ X = 7 := by
  have hs0 : (0 : ℤ) < s := by
    have : 0 < s := by
      rcases Nat.eq_zero_or_pos s with rfl | h
      · simp at hs
      · exact h
    exact_mod_cast this
  have hU : (u : ℤ) ^ 2 * (u : ℤ) ^ 2 + ((u : ℤ) ^ 2 - 1) * ((u : ℤ) ^ 2 - 1) = (s : ℤ) * s := by
    have hu' : (X : ℤ) + 1 = 2 * (u : ℤ) ^ 2 := by exact_mod_cast hu
    have hs' : (X : ℤ) ^ 2 + 1 = 2 * (s : ℤ) ^ 2 := by exact_mod_cast hs
    have hX : (X : ℤ) = 2 * (u : ℤ) ^ 2 - 1 := by linarith
    rw [hX] at hs'
    have h2 : 2 * ((u : ℤ) ^ 2 * (u : ℤ) ^ 2 + ((u : ℤ) ^ 2 - 1) * ((u : ℤ) ^ 2 - 1)) =
        2 * ((s : ℤ) * s) := by
      linear_combination hs'
    exact mul_left_cancel₀ two_ne_zero h2
  rcases Nat.even_or_odd u with ⟨v, hv⟩ | ⟨v, hv⟩
  · subst hv
    rcases Nat.eq_zero_or_pos v with rfl | hvpos
    · simp at hu
    have hv' : ((v + v : ℕ) : ℤ) = 2 * (v : ℤ) := by push_cast; ring
    rw [hv'] at hU
    have h1 := pell_pair_even (v := v) (by exact_mod_cast hvpos) hs0 hU
    have hv1 : v = 1 := by
      have : v ^ 2 = 1 := by exact_mod_cast h1
      simpa using this
    subst hv1
    right
    omega
  · subst hv
    have h1 := pell_pair_odd (U := ((2 * v + 1 : ℕ) : ℤ)) hs0 (by push_cast; omega) hU
    have hv0 : v = 0 := by
      have : (2 * v + 1) ^ 2 = 1 ^ 2 := by exact_mod_cast h1
      have := Nat.pow_left_injective two_ne_zero this
      omega
    subst hv0
    left
    omega

section Lifting

variable {R : Type*} [CommRing R]

private theorem map_int_dvd (f : R →+ ℤ) {d : ℤ} {z : R} (h : (d : R) ∣ z) : d ∣ f z := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨f w, by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, Int.cast_id]⟩

private theorem pow_linear (b : R) (k : ℕ) :
    (b - 1) ^ 2 ∣ b ^ k - 1 - (k : R) * (b - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨b * u + k, ?_⟩
    rw [pow_succ, Nat.cast_succ]
    linear_combination b * hu

/-- A leading coordinate of odd multiplicity remains nonzero on taking positive powers. -/
private theorem coord_pow_ne (f : R →+ ℤ) {b : R} {d : ℤ} (hd : d ≠ 0) (hd4 : 4 ∣ d)
    (hb : (2 : R) ∣ b - 1) (hs : ((4 * d : ℤ) : R) ∣ (b - 1) ^ 2)
    (hf : ∃ r : ℤ, Odd r ∧ f (b - 1) = d * r) {k : ℕ} (hk : 0 < k) :
    f (b ^ k - 1) ≠ 0 ∧ f (b ^ k - 1) ≠ -2 := by
  induction k using Nat.strong_induction_on generalizing d b with
  | ind k ih =>
    obtain ⟨r, hr, he⟩ := hf
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ho
    · have hsq : b ^ 2 - 1 = 2 * (b - 1) + (b - 1) ^ 2 := by ring
      have h2 : (2 : R) ∣ b + 1 := by
        rw [show b + 1 = (b - 1) + 2 by ring]
        exact dvd_add hb (dvd_refl _)
      have hfac : b ^ 2 - 1 = (b - 1) * (b + 1) := by ring
      have hs' : ((4 * (2 * d) : ℤ) : R) ∣ (b ^ 2 - 1) ^ 2 := by
        rw [hfac, mul_pow, show 4 * (2 * d) = 4 * d * 2 by ring, Int.cast_mul, Int.cast_ofNat]
        exact mul_dvd_mul hs (h2.trans (dvd_pow_self _ two_ne_zero))
      rw [← two_mul, pow_mul]
      apply ih m (by omega) (mul_ne_zero two_ne_zero hd) (dvd_mul_of_dvd_right hd4 _)
        (hfac ▸ dvd_mul_of_dvd_left hb _) hs' _ (by omega)
      obtain ⟨u, hu⟩ := map_int_dvd f hs
      refine ⟨r + 2 * u, hr.add_even (even_two_mul _), ?_⟩
      rw [hsq, two_mul, map_add, map_add, he, hu]; ring
    · obtain ⟨u, hu⟩ := map_int_dvd f (hs.trans (pow_linear b k))
      rw [map_sub, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, he] at hu
      have eq : f (b ^ k - 1) = d * (k * r + 4 * u) := by linear_combination hu
      have hk' : Odd (k : ℤ) := by exact_mod_cast ho
      have hodd : Odd ((k : ℤ) * r + 4 * u) := (hk'.mul hr).add_even (by exact ⟨2 * u, by ring⟩)
      rw [eq]
      refine ⟨mul_ne_zero hd (by obtain ⟨i, hi⟩ := hodd; omega), fun h => ?_⟩
      have : (4 : ℤ) ∣ -2 := h ▸ dvd_mul_of_dvd_left hd4 _
      norm_num at this

private theorem coord_mul_pow (f : R →+ ℤ) {a b : R} {d : ℤ} (hd : d ≠ 0) (hd4 : 4 ∣ d)
    (ha : f a = 1) (hb : (2 : R) ∣ b - 1) (hs : ((4 * d : ℤ) : R) ∣ (b - 1) ^ 2)
    (hf : ∃ r : ℤ, Odd r ∧ f (a * b) - 1 = d * r) {k : ℕ} (hk : 0 < k) :
    ¬ (f (a * b ^ k) = 1 ∨ f (a * b ^ k) = -1) := by
  let g : R →+ ℤ := { toFun := fun z => f (a * z)
                      map_zero' := by simp
                      map_add' := by intros; rw [mul_add, map_add] }
  have he (b : R) : g (b - 1) = f (a * b) - 1 := by
    change f (a * (b - 1)) = _
    rw [mul_sub, mul_one, map_sub, ha]
  have h := coord_pow_ne g hd hd4 hb hs (by rw [he]; exact hf) hk
  rw [he] at h
  omega

end Lifting

/-! ### Eisenstein integers -/

namespace Eisenstein

open NumberField IsCyclotomicExtension.Rat.Three

open MetaMathlibExt.Eisenstein

private abbrev K := CyclotomicField 3 ℚ
private abbrev E := 𝓞 K

private instance instCyclotomic : IsCyclotomicExtension {3} ℚ K :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

private instance instNumberField : NumberField K := IsCyclotomicExtension.numberField {3} ℚ K

private instance instPrincipal : IsPrincipalIdealRing E := IsCyclotomicExtension.Rat.three_pid K

private theorem root_spec : IsPrimitiveRoot (IsCyclotomicExtension.zeta 3 ℚ K) 3 :=
  IsCyclotomicExtension.zeta_spec 3 ℚ K

private noncomputable abbrev ζ : E := root_spec.toInteger

private theorem root_quadratic : ζ ^ 2 + ζ + 1 = 0 := eta_sq_add_eta_add_one root_spec

private theorem pair_mul (a b c d : ℤ) :
    pair a b * pair c d = pair (a * c - b * d) (a * d + b * c - b * d) := by
  simp only [pair, Int.cast_sub, Int.cast_mul, Int.cast_add]
  linear_combination (b : E) * (d : E) * root_quadratic

private theorem pair_int (n : ℤ) : pair n 0 = n := by simp [pair]

private theorem unit_pow_six (u : Eˣ) : (u : E) ^ 6 = 1 := by
  have h3 : ζ ^ 3 = 1 := root_spec.toInteger_cube_eq_one
  have hu := IsCyclotomicExtension.Rat.Three.Units.mem root_spec u
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  suffices h : (u : E) ^ 3 = 1 ∨ (u : E) ^ 3 = -1 by
    rcases h with h | h <;> rw [show 6 = 3 * 2 by rfl, pow_mul, h] <;> norm_num
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  · left; norm_num
  · right; norm_num
  · left; exact h3
  · right; linear_combination -h3
  · left; linear_combination (ζ ^ 3 + 1) * h3
  · right; linear_combination -(ζ ^ 3 + 1) * h3

/-- The Lucas sequence `V_k(s, m)`. -/
private def lucasV (s m : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => s
  | k + 2 => s * lucasV s m (k + 1) - m * lucasV s m k

private theorem lucasV_dvd (s m : ℤ) (j : ℕ) : s ∣ lucasV s m (2 * j + 1) := by
  induction j with
  | zero => simp [lucasV]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, lucasV]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)

private theorem lucasV_sign {s m : ℤ} (hs : s ^ 2 = 1) (k : ℕ) :
    lucasV s m k = s ^ k * lucasV 1 m k ∧
      lucasV s m (k + 1) = s ^ (k + 1) * lucasV 1 m (k + 1) := by
  induction k with
  | zero => simp [lucasV]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [lucasV, lucasV, ih.1, ih.2]
    linear_combination (m * lucasV 1 m k * s ^ k) * hs

private theorem lucasV_expand (m : ℤ) (j : ℕ) :
    (∃ R, 2 * lucasV 1 m (j + 3) = 2 - 2 * (j + 3) * m + (j + 3) * j * m ^ 2 + m ^ 3 * R) ∧
    (∃ R, 2 * lucasV 1 m (j + 4) = 2 - 2 * (j + 4) * m +
      (j + 4) * (j + 1) * m ^ 2 + m ^ 3 * R) := by
  induction j with
  | zero =>
    refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩ <;> simp [lucasV] <;> ring
  | succ j ih =>
    obtain ⟨⟨R, hR⟩, ⟨R', hR'⟩⟩ := ih
    refine ⟨⟨R', ?_⟩, ⟨R' - (j + 3) * j - m * R, ?_⟩⟩
    · rw [show j + 1 + 3 = j + 4 by ring]
      push_cast
      linear_combination hR'
    · rw [show j + 1 + 4 = (j + 3) + 2 by ring, lucasV, show j + 3 + 1 = j + 4 by ring]
      push_cast
      linear_combination hR' - m * hR
private theorem pair_add (a b c d : ℤ) : pair a b + pair c d = pair (a + c) (b + d) := by
  simp only [pair, Int.cast_add]; ring

/-- Coordinates of `pair c d ^ k`. -/
private def coord (c d : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => ((coord c d k).1 * c - (coord c d k).2 * d,
      (coord c d k).1 * d + (coord c d k).2 * c - (coord c d k).2 * d)

private theorem pow_pair_eq (c d : ℤ) (k : ℕ) :
    pair c d ^ k = pair (coord c d k).1 (coord c d k).2 := by
  induction k with
  | zero => simp [pair, coord]
  | succ k ih => rw [pow_succ, ih, pair_mul]; rfl

private theorem pow_conj_eq (c d : ℤ) (k : ℕ) :
    pair (c - d) (-d) ^ k = pair ((coord c d k).1 - (coord c d k).2) (-(coord c d k).2) := by
  induction k with
  | zero => simp [pair, coord]
  | succ k ih =>
    rw [pow_succ, ih, pair_mul]
    simp only [coord]
    congr 1 <;> ring

private theorem trace_coord (c d : ℤ) (k : ℕ) :
    2 * (coord c d k).1 - (coord c d k).2 = lucasV (2 * c - d) (c ^ 2 - c * d + d ^ 2) k ∧
    2 * (coord c d (k + 1)).1 - (coord c d (k + 1)).2 =
      lucasV (2 * c - d) (c ^ 2 - c * d + d ^ 2) (k + 1) := by
  induction k with
  | zero => simp [coord, lucasV]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [lucasV, ← ih.1, ← ih.2]
    simp only [coord]
    ring

private noncomputable def second (z : E) : ℤ := (exists_pair z).choose_spec.choose

private theorem second_pair (a b : ℤ) : second (pair a b) = b :=
  (pair_eq (exists_pair (pair a b)).choose_spec.choose_spec).2.symm

private noncomputable def im : E →+ ℤ where
  toFun := second
  map_zero' := by simpa [pair] using second_pair 0 0
  map_add' x y := by
    obtain ⟨a, b, rfl⟩ := exists_pair x
    obtain ⟨c, d, rfl⟩ := exists_pair y
    rw [pair_add, second_pair, second_pair, second_pair]

private theorem im_pair (a b : ℤ) : im (pair a b) = b := second_pair _ _

private theorem six_block (t : ℤ) :
    ((4 * t : ℤ) : E) ∣ pair (2 * t) 1 ^ 6 - 1 := by
  refine ⟨pair (16 * t ^ 5 - 60 * t ^ 3 + 40 * t ^ 2 - 3)
    (48 * t ^ 4 - 60 * t ^ 3 + 15 * t - 3), ?_⟩
  rw [pow_pair_eq, ← pair_int, pair_mul, sub_eq_iff_eq_add,
    show (1 : E) = pair 1 0 by simp [pair], pair_add]
  congr 1 <;> norm_num [coord] <;> ring

private theorem seven_coord (t : ℤ) : ∃ r : ℤ, Odd r ∧
    im (pair (2 * t) 1 * (pair (2 * t) 1 ^ 6)) - 1 = (4 * t ^ 2) * r := by
  refine ⟨112 * t ^ 4 - 168 * t ^ 3 + 70 * t - 21,
    ⟨56 * t ^ 4 - 84 * t ^ 3 + 35 * t - 11, by ring⟩, ?_⟩
  rw [← pow_succ', pow_pair_eq, im_pair]
  norm_num [coord]; ring

private theorem five_coord (t : ℤ) :
    im (pair (2 * t) 1 ^ 5) = -1 + 2 * t * (40 * t ^ 3 - 40 * t ^ 2 + 5) := by
  rw [pow_pair_eq, im_pair]
  norm_num [coord]; ring

private theorem coord_one_mod_six {t : ℤ} (ht : t ≠ 0) {k : ℕ} (hk : 0 < k) :
    ¬ (im (pair (2 * t) 1 ^ (6 * k + 1)) = 1 ∨ im (pair (2 * t) 1 ^ (6 * k + 1)) = -1) := by
  rw [pow_succ', pow_mul]
  apply coord_mul_pow im (d := 4 * t ^ 2) (by simp [ht]) (dvd_mul_right _ _) (im_pair _ _) _ _
    (seven_coord t) hk
  · exact dvd_trans (by exact ⟨2 * (t : E), by push_cast; ring⟩) (six_block t)
  · rw [show 4 * (4 * t ^ 2) = (4 * t) ^ 2 by ring, Int.cast_pow]
    exact pow_dvd_pow_of_dvd (six_block t) _

private theorem coord_five_mod_six {t : ℤ} (ht : t ≠ 0) (ht1 : t ≠ 1) (k : ℕ) :
    ¬ (im (pair (2 * t) 1 ^ (6 * k + 5)) = 1 ∨ im (pair (2 * t) 1 ^ (6 * k + 5)) = -1) := by
  let a := pair (2 * t) 1
  have hd : 4 * t ∣ im (a ^ (6 * k + 5)) - im (a ^ 5) := by
    rw [← map_sub, pow_add, pow_mul, ← sub_one_mul]
    apply map_int_dvd
    exact dvd_mul_of_dvd_left ((six_block t).trans (sub_one_dvd_pow_sub_one _ _)) _
  obtain ⟨v, hv⟩ := hd
  have eq : im (a ^ (6 * k + 5)) + 1 = 2 * t * (40 * t ^ 3 - 40 * t ^ 2 + 5 + 2 * v) := by
    rw [show im (a ^ 5) = _ from five_coord t] at hv
    linear_combination hv
  change ¬ (im (a ^ _) = 1 ∨ im (a ^ _) = -1)
  rintro (h | h)
  · have h1 : t ∣ 1 := ⟨40 * t ^ 3 - 40 * t ^ 2 + 5 + 2 * v, by linarith⟩
    have hm := Int.isUnit_iff.mp (isUnit_of_dvd_one h1)
    obtain rfl : t = -1 := hm.resolve_left ht1
    have hsub : ((-3 : ℤ) : E) ∣ a - pair 1 1 := by
      refine ⟨1, ?_⟩
      simp [a, pair]; ring
    have h6 : pair 1 1 ^ 6 = 1 := by
      rw [pow_pair_eq]; norm_num [coord, pair]
    have h5 : im (pair 1 1 ^ 5) = -1 := by rw [pow_pair_eq, im_pair]; norm_num [coord]
    have h' := map_int_dvd im (hsub.trans (sub_dvd_pow_sub_pow a (pair 1 1) (6 * k + 5)))
    rw [map_sub, h, pow_add, pow_mul, h6, one_pow, one_mul, h5] at h'
    norm_num at h'
  · have hr : Odd (40 * t ^ 3 - 40 * t ^ 2 + 5 + 2 * v) :=
      ⟨20 * t ^ 3 - 20 * t ^ 2 + 2 + v, by ring⟩
    have hr0 : 40 * t ^ 3 - 40 * t ^ 2 + 5 + 2 * v ≠ 0 := by obtain ⟨i, hi⟩ := hr; omega
    exact mul_ne_zero (mul_ne_zero two_ne_zero ht) hr0 (by rw [← eq, h]; ring)

private theorem prime_mod_six {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 = 1 := by
    by_contra h
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  omega

private theorem extract_pow {a b : ℤ} {W p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcop : IsCoprime (pair a b) (pair (a - b) (-b)))
    (hprod : pair a b * pair (a - b) (-b) = (W : E) ^ p) :
    ∃ c d : ℤ, pair c d ^ p = pair a b ∧ c ^ 2 - c * d + d ^ 2 = W := by
  obtain ⟨z, ε, hz⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  have hp6 : p * p % 6 = 1 := by
    rcases prime_mod_six hp hp5 with h | h <;> simp [Nat.mul_mod, h]
  have hε : ((ε : E) ^ p) ^ p = ε := by
    rw [← pow_mul, ← Nat.mod_add_div (p * p) 6, pow_add, hp6, pow_one, pow_mul, unit_pow_six,
      one_pow, mul_one]
  obtain ⟨c, d, hβ⟩ := exists_pair (z * (ε : E) ^ p)
  have hβp : pair c d ^ p = pair a b := by rw [← hβ, mul_pow, hε, hz]
  refine ⟨c, d, hβp, ?_⟩
  rw [pow_pair_eq] at hβp
  obtain ⟨hA, hB⟩ := pair_eq hβp
  set m : ℤ := c ^ 2 - c * d + d ^ 2 with hmdef
  have hm : pair c d * pair (c - d) (-d) = pair m 0 := by
    rw [pair_mul]; congr 1 <;> ring
  have hmW : pair (m ^ p) 0 = pair ((W : ℤ) ^ p) 0 := by
    rw [pair_int, pair_int, Int.cast_pow, ← pair_int, ← hm, mul_pow, pow_pair_eq, pow_conj_eq,
      hA, hB, hprod]
    push_cast; rfl
  have hm0 : 0 ≤ m := by nlinarith [sq_nonneg (c - d), sq_nonneg c, sq_nonneg d]
  exact (pow_left_inj₀ hm0 (by positivity) hp.ne_zero).mp (pair_eq hmW).1

private theorem normalise_pow {c d : ℤ} {p : ℕ} (ho : Odd p) (he : im (pair c d ^ p) = 1) :
    ∃ t : ℤ, (im (pair (2 * t) 1 ^ p) = 1 ∨ im (pair (2 * t) 1 ^ p) = -1) ∧
      (2 * t) ^ 2 - 2 * t + 1 = c ^ 2 - c * d + d ^ 2 := by
  have hd : d ∣ 1 := by
    have hd' : (d : E) ∣ pair c d - c := ⟨ζ, by simp [pair]⟩
    have h := map_int_dvd im (hd'.trans (sub_dvd_pow_sub_pow (pair c d) (c : E) p))
    rwa [map_sub, he, ← Int.cast_pow, ← pair_int, im_pair, sub_zero] at h
  obtain ⟨s, hs, hnorm⟩ : ∃ s : ℤ, (im (pair s 1 ^ p) = 1 ∨ im (pair s 1 ^ p) = -1) ∧
      s ^ 2 - s + 1 = c ^ 2 - c * d + d ^ 2 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with rfl | rfl
    · exact ⟨c, Or.inl he, by ring⟩
    · refine ⟨-c, Or.inr ?_, by ring⟩
      rw [show pair (-c) 1 = -pair c (-1) by simp [pair]; ring, ho.neg_pow, map_neg, he]
  rcases Int.even_or_odd s with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t, by rw [show 2 * t = s by omega]; exact hs,
      by rw [show 2 * t = s by omega]; exact hnorm⟩
  · refine ⟨-t, ?_, by rw [← hnorm, ht]; ring⟩
    rw [show pair (2 * -t) 1 = -pair (s - 1) (-1) by rw [ht]; simp [pair]; ring,
      ho.neg_pow, map_neg, pow_conj_eq, im_pair, neg_neg]
    rwa [pow_pair_eq, im_pair] at hs

private theorem pair_coprime_of_mod_three {X : ℕ} (h3 : X % 3 ≠ 1) :
    IsCoprime (pair (-(X : ℤ)) 1) (pair (-(X : ℤ) - 1) (-1)) := by
  let a := -(X : ℤ)
  change IsCoprime (pair a 1) (pair (a - 1) (-1))
  obtain ⟨v, w, hw⟩ : ∃ v w : ℤ, v * (2 * a - 1) + w * 3 = 1 := by
    rcases (show (2 * a - 1) % 3 = 1 ∨ (2 * a - 1) % 3 = 2 by dsimp [a]; omega) with h1 | h1
    · exact ⟨1, -((2 * a - 1) / 3), by omega⟩
    · exact ⟨-1, (2 * a - 1) / 3 + 1, by omega⟩
  have he : (v : E) * (2 * a - 1) + w * 3 = 1 := by exact_mod_cast hw
  refine ⟨(v : E) - w * (1 + 2 * ζ), (v : E) + w * (1 + 2 * ζ), ?_⟩
  unfold pair; push_cast
  linear_combination he - 4 * (w : E) * root_quadratic

private theorem thue_reduce {X W : ℕ} (h3 : X % 3 ≠ 1) (h : 1 + X + X ^ 2 = W ^ 3) :
    ∃ r s : ℤ, r ^ 3 - 3 * r * s ^ 2 + s ^ 3 = 1 ∧
      (3 * r * s * (r - s) = -(X : ℤ) ∨ 3 * r * s * (r - s) = X + 1) := by
  let a := -(X : ℤ)
  have hprod : pair a 1 * pair (a - 1) (-1) = (W : E) ^ 3 := by
    have he : (1 : E) + X + (X : E) ^ 2 = (W : E) ^ 3 := by exact_mod_cast h
    unfold pair a; push_cast
    linear_combination he - root_quadratic
  obtain ⟨z, ε, he⟩ := exists_associated_pow_of_mul_eq_pow' (pair_coprime_of_mod_three h3) hprod
  obtain ⟨r, s, u, hu, he⟩ : ∃ r s : ℤ, ∃ u : E,
      (u = 1 ∨ u = ζ ∨ u = ζ ^ 2) ∧ pair r s ^ 3 * u = pair a 1 := by
    have hu := IsCyclotomicExtension.Rat.Three.Units.mem root_spec ε
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    have hh : ∃ y u : E, (u = 1 ∨ u = ζ ∨ u = ζ ^ 2) ∧ y ^ 3 * u = pair a 1 := by
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Units.val_one, Units.val_neg, Units.val_pow_eq_pow_val, IsUnit.unit_spec] at he
      · exact ⟨z, 1, Or.inl rfl, he⟩
      · exact ⟨-z, 1, Or.inl rfl, by linear_combination he⟩
      · exact ⟨z, ζ, Or.inr (Or.inl rfl), he⟩
      · exact ⟨-z, ζ, Or.inr (Or.inl rfl), by linear_combination he⟩
      · exact ⟨z, ζ ^ 2, Or.inr (Or.inr rfl), he⟩
      · exact ⟨-z, ζ ^ 2, Or.inr (Or.inr rfl), by linear_combination he⟩
    obtain ⟨y, u, hu, hy⟩ := hh
    obtain ⟨r, s, rfl⟩ := exists_pair y
    exact ⟨r, s, u, hu, hy⟩
  have hz : ζ = pair 0 1 := by simp [pair]
  have hc : pair r s ^ 3 = pair (r ^ 3 - 3 * r * s ^ 2 + s ^ 3) (3 * r * s * (r - s)) := by
    rw [pow_pair_eq]; congr 1 <;> norm_num [coord] <;> ring
  rw [hc] at he
  rcases hu with rfl | rfl | rfl
  · rw [mul_one] at he
    have hh := (pair_eq he).2
    have : (3 : ℤ) ∣ 1 := ⟨r * s * (r - s), by linear_combination -hh⟩
    norm_num at this
  · rw [hz, pair_mul] at he
    obtain ⟨h1, h2⟩ := pair_eq he
    refine ⟨r - s, -s, by linear_combination h2, Or.inl ?_⟩
    dsimp [a] at h1; linear_combination h1
  · rw [hz, sq (pair 0 1), pair_mul, pair_mul] at he
    obtain ⟨h1, h2⟩ := pair_eq he
    refine ⟨-r, -s, by linear_combination h2, Or.inr ?_⟩
    dsimp [a] at h1; linear_combination -h1 + h2

private theorem no_prime_pow {X W p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hX : 1 ≤ X) (h3 : X % 3 ≠ 1) : 1 + X + X ^ 2 ≠ W ^ p := by
  intro h
  let a := -(X : ℤ)
  have hcop := pair_coprime_of_mod_three h3
  have hprod : pair a 1 * pair (a - 1) (-1) = (W : E) ^ p := by
    have he : (1 : E) + X + (X : E) ^ 2 = (W : E) ^ p := by exact_mod_cast h
    unfold pair a; push_cast
    linear_combination he - root_quadratic
  obtain ⟨c, d, he, hnorm⟩ := extract_pow hp hp5 hcop hprod
  obtain ⟨t, ht, htW⟩ := normalise_pow (c := c) (d := d) (hp.odd_of_ne_two (by omega))
    (by rw [he, im_pair])
  rw [hnorm] at htW
  have ht0 : t ≠ 0 := by
    rintro rfl
    have hw : W = 1 := by norm_num at htW; omega
    rw [hw, one_pow] at h; omega
  rcases prime_mod_six hp hp5 with h6 | h6
  · obtain ⟨k, rfl⟩ : ∃ k, p = 6 * k + 1 := ⟨p / 6, by omega⟩
    exact coord_one_mod_six ht0 (by omega) ht
  · have ht1 : t ≠ 1 := by
      rintro rfl
      have hw : W = 3 := by norm_num at htW; omega
      rw [hw] at h
      have hmod := (ZMod.natCast_eq_zero_iff (1 + X + X ^ 2) 3).mpr
        (h ▸ dvd_pow_self _ hp.ne_zero)
      push_cast at hmod
      have hX' : (X : ZMod 3) ≠ 1 := by
        intro h1
        exact h3 (by simpa using (ZMod.natCast_eq_natCast_iff' X 1 3).mp (by simp [h1]))
      generalize (X : ZMod 3) = x at hmod hX'
      revert x; decide
    obtain ⟨k, rfl⟩ : ∃ k, p = 6 * k + 5 := ⟨p / 6, by omega⟩
    exact coord_five_mod_six ht0 ht1 k ht

/-- `3 t ^ 2 + 3 t + 1 = (t + 1) ^ 3 - t ^ 3` with `t ≥ 1` is not a `p`-th power for a prime
`p ≥ 5`. -/
private theorem three_sq_add_three_add_one_ne_pow {t W p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ht : 1 ≤ t) : 3 * t ^ 2 + 3 * t + 1 ≠ W ^ p := by
  intro hW
  have hWz : (3 * (t : ℤ) ^ 2 + 3 * t + 1) = (W : ℤ) ^ p := by exact_mod_cast hW
  -- `α = (t + 1) + (2 t + 1) ζ` has norm `3 t ^ 2 + 3 t + 1` and trace `1`.
  have hprod : pair (t + 1) (2 * t + 1) * pair ((t + 1) - (2 * t + 1)) (-(2 * t + 1)) =
      (W : E) ^ p := by
    rw [pair_mul]
    have h' : pair ((t + 1) * ((t + 1) - (2 * t + 1)) - (2 * t + 1) * -(2 * t + 1))
        ((t + 1) * -(2 * t + 1) + (2 * t + 1) * ((t + 1) - (2 * t + 1)) -
          (2 * t + 1) * -(2 * t + 1)) = pair ((W : ℤ) ^ p) 0 := by
      congr 1
      · rw [← hWz]; ring
      · ring
    rw [h', pair_int]; push_cast; rfl
  have hcop : IsCoprime (pair (t + 1) (2 * t + 1))
      (pair ((t + 1) - (2 * t + 1)) (-(2 * t + 1))) :=
    ⟨1, 1, by rw [one_mul, one_mul, pair_add,
      show ((t : ℤ) + 1 + (t + 1 - (2 * t + 1))) = 1 by ring,
      show (2 * (t : ℤ) + 1 + -(2 * t + 1)) = 0 by ring, pair_int, Int.cast_one]⟩
  obtain ⟨c, d, hβp, hmW'⟩ := extract_pow hp hp5 hcop hprod
  rw [pow_pair_eq] at hβp
  obtain ⟨hA, hB⟩ := pair_eq hβp
  set m : ℤ := c ^ 2 - c * d + d ^ 2 with hmdef
  -- the trace of `pair c d ^ p` is `1`
  have hV : lucasV (2 * c - d) m p = 1 := by
    rw [hmdef, ← (trace_coord c d p).1, hA, hB]; ring
  have hp2 : p % 2 = 1 := by
    by_contra h
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  obtain ⟨j, hj⟩ : ∃ j, p = 2 * j + 1 := ⟨p / 2, by omega⟩
  have hS1 : 2 * c - d = 1 ∨ 2 * c - d = -1 := by
    have hdvd : (2 * c - d) ∣ 1 := hV ▸ hj ▸ lucasV_dvd (2 * c - d) m j
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
  have hs : (2 * c - d) ^ 2 = 1 := by rcases hS1 with h | h <;> rw [h] <;> norm_num
  have hSp : (2 * c - d) ^ p = 1 ∨ (2 * c - d) ^ p = -1 := by
    rcases hS1 with h | h
    · left; rw [h, one_pow]
    · right; rw [h, hj, pow_succ, pow_mul]; norm_num
  have hV1 : lucasV 1 m p = (2 * c - d) ^ p := by
    have h1 := (lucasV_sign (m := m) hs p).1
    rw [hV] at h1
    have : ((2 * c - d) ^ p) ^ 2 = 1 := by rw [← pow_mul, mul_comm p 2, pow_mul, hs, one_pow]
    linear_combination (-(2 * c - d) ^ p) * h1 - lucasV 1 m p * this
  obtain ⟨R, hR⟩ := (lucasV_expand m (p - 3)).1
  rw [show p - 3 + 3 = p by omega, hV1] at hR
  push_cast [show 3 ≤ p by omega] at hR
  -- `W` is odd and at least two
  have hWodd : Odd W := by
    rcases Nat.even_or_odd W with he | ho
    · exfalso
      have h1 : Even (W ^ p) := (Nat.even_pow.mpr ⟨he, hp.ne_zero⟩)
      rw [← hW] at h1
      have h2 : Even (3 * t ^ 2 + 3 * t) := by
        rw [show 3 * t ^ 2 + 3 * t = 3 * (t * (t + 1)) by ring]
        exact (Nat.even_mul_succ_self t).mul_left 3
      exact (Nat.not_even_iff_odd.mpr (h2.add_one)) h1
    · exact ho
  have hW2 : 2 ≤ W := by
    rcases Nat.lt_or_ge W 2 with h | h
    · interval_cases W
      · rw [zero_pow hp.ne_zero] at hW; omega
      · rw [one_pow] at hW; nlinarith
    · exact h
  have hmcop : IsCoprime m 2 := by
    obtain ⟨k, hk⟩ := hWodd
    exact ⟨1, -k, by rw [hmW', hk]; push_cast; ring⟩
  have hm2 : (2 : ℤ) ≤ m := by rw [hmW']; exact_mod_cast hW2
  rcases hSp with h | h
  · -- `m` divides `2 p`, hence `m = p`, and then `p` divides `2`
    rw [h] at hR
    have hQ : -2 * (p : ℤ) + p * (p - 3) * m + m ^ 2 * R = 0 := by
      have : m * (-2 * (p : ℤ) + p * (p - 3) * m + m ^ 2 * R) = 0 := by linear_combination -hR
      rcases mul_eq_zero.mp this with h0 | h0
      · omega
      · exact h0
    have hdvd : m ∣ 2 * p := ⟨p * (p - 3) + m * R, by linear_combination -hQ⟩
    have hdvd' : m ∣ (p : ℤ) := hmcop.dvd_of_dvd_mul_left hdvd
    rw [hmW'] at hdvd'
    rcases (Nat.dvd_prime hp).mp (Int.natCast_dvd_natCast.mp hdvd') with h1 | h1
    · omega
    · rw [hmW', h1] at hQ
      have h2 : (p : ℤ) ∣ 2 := ⟨p - 3 + R, by
        have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        apply mul_left_cancel₀ hp0
        linear_combination -hQ⟩
      have h2' : p ∣ 2 := by exact_mod_cast h2
      have := Nat.le_of_dvd two_pos h2'
      omega
  · -- `m` divides `4`
    rw [h] at hR
    have hdvd : m ∣ 4 := ⟨-(-2 * (p : ℤ) + p * (p - 3) * m + m ^ 2 * R), by linear_combination -hR⟩
    have h4 : IsCoprime m 4 := by simpa using hmcop.pow_right (n := 2)
    have h1 : m ∣ 1 := h4.dvd_of_dvd_mul_left (by simpa using hdvd)
    have := Int.le_of_dvd one_pos h1
    omega
end Eisenstein

/-! ### Values of `X ^ 2 + 1` and `X ^ 2 + X + 1` -/

/-- Lebesgue's theorem for odd prime exponents: `X ^ 2 + 1` is not a `p`-th power. -/
private theorem sq_add_one_ne_pow {X W p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hX : 1 ≤ X) :
    1 + X ^ 2 ≠ W ^ p := by
  intro h
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hW : 2 ≤ W := by
    rcases Nat.lt_or_ge W 2 with hW | hW
    · interval_cases W
      · rw [zero_pow hp.ne_zero] at h; omega
      · rw [one_pow] at h; nlinarith
    · exact hW
  rcases Nat.even_or_odd W with ⟨c, rfl⟩ | hWo
  · -- an even `W` makes `1 + X ^ 2` divisible by `8`
    have h8 : 8 ∣ 1 + X ^ 2 := by
      rw [h, ← two_mul, mul_pow]
      exact dvd_mul_of_dvd_left (Nat.dvd_trans (by norm_num : 8 ∣ 2 ^ 3) (pow_dvd_pow 2 hp3)) _
    have h8' : ((1 + X ^ 2 : ℕ) : ZMod 8) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h8
    push_cast at h8'
    generalize (X : ZMod 8) = Z at h8'
    revert Z; decide
  · have := prime_pair_pow_sub_pow_eq_sq_iff.eq_one_of_pow_eq_one_add_sq hWo (by omega)
      hp.ne_zero h.symm
    omega

namespace Gaussian

private def diff : GaussianInt →+ ℤ where
  toFun z := z.re - z.im
  map_zero' := by simp
  map_add' := by intros; simp; ring

private theorem diff_def (z : GaussianInt) : diff z = z.re - z.im := rfl

private theorem block_dvd (t : ℤ) :
    ((8 * t : ℤ) : GaussianInt) ∣ (⟨1 + 2 * t, 2 * t⟩ : GaussianInt) ^ 4 - 1 := by
  refine ⟨⟨1 - 8 * t ^ 2 - 8 * t ^ 3, 1 + 6 * t + 8 * t ^ 2⟩, ?_⟩
  ext <;> simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

private theorem block_dvd' (t : ℤ) :
    ((8 * t : ℤ) : GaussianInt) ∣ (⟨1 - 2 * t, 2 * t⟩ : GaussianInt) ^ 4 - 1 := by
  refine ⟨⟨-1 + 8 * t ^ 2 - 8 * t ^ 3, 1 - 6 * t + 8 * t ^ 2⟩, ?_⟩
  ext <;> simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

private theorem one_mod_four {t : ℤ} (ht : t ≠ 0) {k : ℕ} (hk : 0 < k) :
    ¬ IsUnit (diff ((⟨1 + 2 * t, 2 * t⟩ : GaussianInt) ^ (4 * k + 1))) := by
  rw [Int.isUnit_iff, pow_succ', pow_mul]
  apply coord_mul_pow diff (d := 16 * t ^ 2) (by simp [ht]) ⟨4 * t ^ 2, by ring⟩
    (by simp [diff_def]) _ _ _ hk
  · exact dvd_trans (by exact ⟨4 * (t : GaussianInt), by push_cast; ring⟩) (block_dvd t)
  · rw [show 4 * (16 * t ^ 2) = (8 * t) ^ 2 by ring, Int.cast_pow]
    exact pow_dvd_pow_of_dvd (block_dvd t) _
  · refine ⟨-5 * (1 + 2 * t) ^ 2, ⟨-3 - 10 * t - 10 * t ^ 2, by ring⟩, ?_⟩
    simp [diff_def, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring

private theorem three_mod_four {t : ℤ} (ht : t ≠ 0) (k : ℕ) :
    ¬ IsUnit (diff ((⟨1 - 2 * t, 2 * t⟩ : GaussianInt) ^ (4 * k + 3))) := by
  let a : GaussianInt := ⟨1 - 2 * t, 2 * t⟩
  have hd : 8 * t ∣ diff (a ^ (4 * k + 3)) - diff (a ^ 3) := by
    rw [← map_sub, pow_add, pow_mul, ← sub_one_mul]
    exact map_int_dvd diff (dvd_mul_of_dvd_left ((block_dvd' t).trans
      (sub_one_dvd_pow_sub_one _ _)) _)
  obtain ⟨v, hv⟩ := hd
  have he : diff (a ^ 3) = 1 - 12 * t * (1 - 2 * t) := by
    simp [a, diff_def, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
  have hfin : diff (a ^ (4 * k + 3)) = 1 + 4 * (t * (-3 + 6 * t + 2 * v)) := by
    linear_combination hv + he
  have hn := mul_ne_zero ht (show -3 + 6 * t + 2 * v ≠ 0 by omega)
  change ¬ IsUnit (diff (a ^ (4 * k + 3)))
  rw [Int.isUnit_iff, hfin]; omega

private theorem divides_diff (g : GaussianInt) (k : ℕ) :
    g.re - g.im ∣ diff (g ^ (4 * k + 1)) ∧ g.re + g.im ∣ diff (g ^ (4 * k + 3)) := by
  have step (z : GaussianInt) : diff (z * g ^ 4) = diff z * (g ^ 4).re -
      (z.im + z.re) * (4 * g.re * g.im * (g.re - g.im) * (g.re + g.im)) := by
    simp [diff_def, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  induction k with
  | zero =>
    refine ⟨by simp [diff_def], ⟨g.re ^ 2 - 4 * g.re * g.im + g.im ^ 2, ?_⟩⟩
    simp [diff_def, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
  | succ k ih =>
    rw [show 4 * (k + 1) + 1 = (4 * k + 1) + 4 by omega,
      show 4 * (k + 1) + 3 = (4 * k + 3) + 4 by omega, pow_add, pow_add g (4 * k + 3), step, step]
    exact ⟨dvd_sub (ih.1.mul_right _) (dvd_mul_of_dvd_right ((dvd_mul_left _ _).mul_right _) _),
      dvd_sub (ih.2.mul_right _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)⟩

private theorem normalise {p : ℕ} (hp : Odd p) (g : GaussianInt) (h : IsUnit (diff (g ^ p))) :
    ∃ a t : ℤ, g.norm = a ^ 2 + (2 * t) ^ 2 ∧
      IsUnit (diff ((⟨a, 2 * t⟩ : GaussianInt) ^ p)) := by
  have hd : IsUnit (g.re - g.im) ∨ IsUnit (g.re + g.im) := by
    obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 1 ∨ p = 4 * k + 3 := by
      obtain ⟨m, rfl⟩ := hp; exact ⟨(2 * m + 1) / 4, by omega⟩
    rcases hk with rfl | rfl
    · exact Or.inl (isUnit_of_dvd_unit (divides_diff g k).1 h)
    · exact Or.inr (isUnit_of_dvd_unit (divides_diff g k).2 h)
  rw [Int.isUnit_iff, Int.isUnit_iff] at hd
  have he : Even g.im ∨ Even g.re := by rw [Int.even_iff, Int.even_iff]; omega
  rcases he with ⟨t, ht⟩ | ⟨t, ht⟩
  · refine ⟨g.re, t, ?_, ?_⟩
    · change g.re * g.re - -1 * g.im * g.im = _; rw [ht]; ring
    · rwa [show (⟨g.re, 2 * t⟩ : GaussianInt) = g by ext <;> simp [ht, two_mul]]
  · refine ⟨g.im, t, ?_, ?_⟩
    · change g.re * g.re - -1 * g.im * g.im = _; rw [ht]; ring
    let i : GaussianInt := ⟨0, 1⟩
    rw [show (⟨g.im, 2 * t⟩ : GaussianInt) = i * star g by
      ext <;> simp [i, ht, two_mul, Zsqrtd.re_mul, Zsqrtd.im_mul], mul_pow, ← star_pow]
    have hi : i ^ p = i ∨ i ^ p = -i := by
      obtain ⟨m, rfl⟩ := hp
      rw [pow_succ, pow_mul, show i ^ 2 = -1 by decide]
      rcases Nat.even_or_odd m with h | h
      · left; rw [h.neg_one_pow, one_mul]
      · right; rw [h.neg_one_pow, neg_one_mul]
    simp only [Int.isUnit_iff, diff_def] at h ⊢
    rcases hi with hi | hi <;> rw [hi] <;>
      simp [-star_pow, i, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega

private theorem norm_eq_one {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) (g : GaussianInt)
    (h : IsUnit (diff (g ^ p))) : g.norm = 1 := by
  obtain ⟨a, t, hn, hpow⟩ := normalise hp g h
  have hneg : IsUnit (diff ((⟨-a, 2 * -t⟩ : GaussianInt) ^ p)) := by
    rw [show (⟨-a, 2 * -t⟩ : GaussianInt) = -(⟨a, 2 * t⟩ : GaussianInt) by
      ext <;> simp, hp.neg_pow, map_neg]
    exact hpow.neg
  obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 1 ∨ p = 4 * k + 3 := by
    obtain ⟨m, rfl⟩ := hp; exact ⟨(2 * m + 1) / 4, by omega⟩
  have hunit : IsUnit (a - 2 * t) ∨ IsUnit (a + 2 * t) := by
    rcases hk with rfl | rfl
    · exact Or.inl (isUnit_of_dvd_unit (divides_diff ⟨a, 2 * t⟩ k).1 hpow)
    · exact Or.inr (isUnit_of_dvd_unit (divides_diff ⟨a, 2 * t⟩ k).2 hpow)
  by_cases ht : t = 0
  · simp only [ht, mul_zero, sub_zero, add_zero, or_self, Int.isUnit_iff] at hunit
    rcases hunit with rfl | rfl <;> norm_num [hn, ht]
  exfalso
  rcases hk with rfl | rfl
  · have hu := isUnit_of_dvd_unit (divides_diff ⟨a, 2 * t⟩ k).1 hpow
    change IsUnit (a - 2 * t) at hu
    rcases Int.isUnit_iff.mp hu with h1 | h1
    · rw [show a = 1 + 2 * t by omega] at hpow
      exact one_mod_four ht (by omega) hpow
    · rw [show -a = 1 + 2 * -t by omega] at hneg
      exact one_mod_four (neg_ne_zero.mpr ht) (by omega) hneg
  · have hu := isUnit_of_dvd_unit (divides_diff ⟨a, 2 * t⟩ k).2 hpow
    change IsUnit (a + 2 * t) at hu
    rcases Int.isUnit_iff.mp hu with h1 | h1
    · rw [show a = 1 - 2 * t by omega] at hpow
      exact three_mod_four ht k hpow
    · rw [show -a = 1 - 2 * -t by omega] at hneg
      exact three_mod_four (neg_ne_zero.mpr ht) k hneg

/-- `X ^ 2 + 1 = 2 W ^ p` for an odd prime `p` forces `X = 1`. -/
private theorem eq_one {X W p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : 1 + X ^ 2 = 2 * W ^ p) : X = 1 := by
  have ho := hp.odd_of_ne_two hp2
  have hX : Odd X := by
    rw [← Nat.not_even_iff_odd, ← Nat.even_pow' two_ne_zero, Nat.even_iff]; omega
  obtain ⟨m, rfl⟩ := hX
  let u : GaussianInt := ⟨(m : ℤ) + 1, m⟩
  have hn : u.norm = (W : ℤ) ^ p := by
    have hn' : (1 : ℤ) + (2 * (m : ℤ) + 1) ^ 2 = 2 * (W : ℤ) ^ p := by exact_mod_cast h
    change ((m : ℤ) + 1) * (m + 1) - -1 * (m : ℤ) * m = _
    linarith
  have hc : IsCoprime u (star u) := by
    refine ⟨⟨1, -(m : ℤ)⟩, ⟨-(m : ℤ), 0⟩, ?_⟩
    ext <;> simp [u, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
  have hprod : u * star u = (W : GaussianInt) ^ p := by
    rw [← Zsqrtd.norm_eq_mul_conj, hn]; push_cast; rfl
  obtain ⟨g, e, he⟩ := exists_associated_pow_of_mul_eq_pow' hc hprod
  have he4 : (e : GaussianInt) ^ 4 = 1 := by
    rcases (GaussianInt.gaussianInt_isUnit_iff _).mp e.isUnit with hh | hh | hh | hh <;>
      rw [hh] <;> decide
  have hpp : p * p % 4 = 1 := by
    obtain ⟨a, rfl⟩ := ho
    rw [Nat.mul_mod]
    rcases (show (2 * a + 1) % 4 = 1 ∨ (2 * a + 1) % 4 = 3 by omega) with ha | ha <;> rw [ha]
  have hpow : ((e : GaussianInt) ^ p) ^ p = e := by
    rw [← pow_mul, ← Nat.mod_add_div (p * p) 4, pow_add, hpp, pow_mul, he4, one_pow,
      mul_one, pow_one]
  have hroot : (g * (e : GaussianInt) ^ p) ^ p = u := by rw [mul_pow, hpow, he]
  have h1 := norm_eq_one ho (by have := hp.two_le; omega) (g * (e : GaussianInt) ^ p)
    (by rw [hroot]; simp [diff_def, u])
  have hw : W ^ p = 1 := by
    have : (W : ℤ) ^ p = 1 := by rw [← hn, ← hroot, Zsqrtd.norm_pow, h1, one_pow]
    exact_mod_cast this
  rw [hw] at h
  nlinarith

end Gaussian

/-- If `1 + X + X ^ 2 = 3 V`, then `X = 3 t + 1` with `3 t ^ 2 + 3 t + 1 = V`. -/
private theorem eq_of_one_add_add_sq_eq_three_mul {X V : ℕ} (h : 1 + X + X ^ 2 = 3 * V) :
    ∃ t, X = 3 * t + 1 ∧ 3 * t ^ 2 + 3 * t + 1 = V := by
  have h3 : (X : ZMod 3) = 1 := by
    have h' := congrArg (fun z : ℕ => (z : ZMod 3)) h
    push_cast at h'
    rw [show (3 : ZMod 3) = 0 from rfl, zero_mul] at h'
    generalize (X : ZMod 3) = Z at h' ⊢
    revert Z; decide
  have hmod : X % 3 = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' X 1 3).mp (by rw [h3]; simp)
    simpa using this
  obtain ⟨t, rfl⟩ : ∃ t, X = 3 * t + 1 := ⟨X / 3, by omega⟩
  refine ⟨t, rfl, ?_⟩
  have : 3 * (3 * t ^ 2 + 3 * t + 1) = 3 * V := by rw [← h]; ring
  omega

/-! ### The cyclic cubic form -/

namespace Thue

private def form (r t : ℤ) : ℤ := r ^ 3 - 3 * r * t ^ 2 - t ^ 3

private theorem lower {r t : ℤ} (hr : 0 < r) (ht : 0 < t) (hF : |form r t| = 1) :
    5 * t ≤ 3 * r := by
  by_contra! h
  have h1 : r ^ 2 < 3 * t ^ 2 := by nlinarith
  have h2 := mul_lt_mul_of_pos_left h1 hr
  have h3 : 1 ≤ t ^ 3 := one_le_pow₀ (by omega)
  have := neg_le_of_abs_le hF.le
  unfold form at this; linarith

private theorem close {r t u v : ℤ} (hr : 0 < r) (ht : 1 < t) (hF : |form r t| = 1)
    (hv : 0 < v) (hu : 5 * v ≤ 3 * u) (hv' : v ≤ 2 * t ^ 2) (ht' : t * |form u v| ≤ 2 * v ^ 2) :
    r * v = t * u := by
  by_contra hne
  have hd := sub_ne_zero.mpr hne
  have ht0 : 0 < t := by omega
  have hrv := mul_le_mul_of_nonneg_right (lower hr ht0 hF) hv.le
  have htu := mul_le_mul_of_nonneg_right hu ht0.le
  have htV : 0 < v * t := by positivity
  let M := (r * v) ^ 2 + (r * v) * (t * u) + (t * u) ^ 2 - 3 * (v * t) ^ 2
  have hm : 5 * (v * t) ^ 2 < M := by
    have h1 : 5 * (v * t) ≤ 3 * (r * v) := by linarith
    have h2 : 5 * (v * t) ≤ 3 * (t * u) := by linarith
    have h3 : 0 < 5 * (v * t) := by positivity
    have h4 := mul_le_mul h1 h2 h3.le (h3.le.trans h1)
    have h5 := pow_le_pow_left₀ h3.le h1 2
    have h6 := pow_le_pow_left₀ h3.le h2 2
    unfold M
    linarith only [h4, h5, h6, show 0 < (v * t) ^ 2 by positivity]
  have he : (r * v - t * u) * M = form r t * v ^ 3 - form u v * t ^ 3 := by
    unfold M form; ring
  have hlow : 5 * (v * t) ^ 2 < |form r t * v ^ 3 - form u v * t ^ 3| := by
    rw [← he, abs_mul, abs_of_pos (show 0 < M by linarith [sq_nonneg (v * t)])]
    have hd' := abs_pos.mpr hd
    exact hm.trans_le (le_mul_of_one_le_left (by linarith [sq_nonneg (v * t)]) (by omega))
  have hhi := hlow.trans_le (abs_sub _ _)
  rw [abs_mul, abs_mul, hF, one_mul, abs_of_pos (by positivity : 0 < v ^ 3),
    abs_of_pos (by positivity : 0 < t ^ 3)] at hhi
  linarith only [hhi, mul_le_mul_of_nonneg_right hv' (sq_nonneg v),
    mul_le_mul_of_nonneg_right ht' (sq_nonneg t), sq_nonneg (v * t)]

private theorem gap {r t u v L H : ℤ} (hr : 0 < r) (ht : 1 < t) (hF : |form r t| = 1)
    (hl : L ≤ t) (hh : t ≤ H) (hv : 0 < v) (hu : 5 * v ≤ 3 * u)
    (hL : 0 ≤ L ∧ v ≤ 2 * L ^ 2) (hH : H * |form u v| ≤ 2 * v ^ 2)
    (hf : 1 < |form u v|) (hcop : IsCoprime u v) : False := by
  have ht0 : 0 < t := by omega
  have hd : r * v - t * u ≠ 0 := by
    intro hz
    obtain ⟨i, j, hij⟩ := hcop
    have hvt : v ∣ t := ⟨i * r + j * t, by linear_combination -i * hz - t * hij⟩
    have htv : t ∣ v := by
      have h1 : t ∣ form r t * v := by
        refine ⟨r ^ 2 * u - 3 * r * t * v - t ^ 2 * v, ?_⟩
        unfold form; linear_combination r ^ 2 * hz
      rcases abs_eq (by decide : (0 : ℤ) ≤ 1) |>.mp hF with h | h <;> simpa [h] using h1
    have he := le_antisymm (Int.le_of_dvd ht0 hvt) (Int.le_of_dvd hv htv)
    subst v
    have hu' : r = u := mul_left_cancel₀ ht0.ne' (by linarith)
    rw [hu'] at hF; omega
  have hv' : v ≤ 2 * t ^ 2 := hL.2.trans (by gcongr; exact hL.1)
  have ht' : t * |form u v| ≤ 2 * v ^ 2 := (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans hH
  exact hd (sub_eq_zero.mpr (close hr ht hF hv hu hv' ht'))

private theorem gap_step {r t L : ℤ} (hr : 0 < r) (ht : 1 < t) (hF : |form r t| = 1)
    (u v H : ℤ) (hl : L < t) (h : 0 < v ∧ 5 * v ≤ 3 * u ∧ (0 ≤ L + 1 ∧ v ≤ 2 * (L + 1) ^ 2) ∧
      H * |form u v| ≤ 2 * v ^ 2 ∧ 1 < |form u v| ∧ Int.gcd u v = 1) : H < t := by
  obtain ⟨hv, hu, hL, hH, hf, hg⟩ := h
  exact lt_of_not_ge fun hh => gap hr ht hF (Int.add_one_le_of_lt hl) hh hv hu hL hH hf
    (Int.isCoprime_iff_gcd_eq_one.mpr hg)

-- Rational approximations to the positive root of the binary cubic, with upper endpoints.
private theorem large {r t : ℤ} (hr : 0 < r) (ht : 1 < t) (hF : |form r t| = 1) :
    (10 ^ 200) ^ 2 < t := by
  have h0 := gap_step hr ht hF 15 8 7 ht (by decide +kernel)
  have h1 := gap_step hr ht hF 109 58 60 h0 (by decide +kernel)
  have h2 := gap_step hr ht hF 5625 2993 9394 h1 (by decide +kernel)
  have h3 := gap_step hr ht hF 313516475 166818632 (8745 * 10 ^ 4) h2 (by decide +kernel)
  have h4 := gap_step hr ht hF
      27627276793772407
      14700166938986090
      (1812 * 10 ^ 13) h3 (by decide +kernel)
  have h5 := gap_step hr ht hF
      456252869914229882040145591815682
      242767081395533633518348310364767
      (3301 * 10 ^ 29) h4 (by decide +kernel)
  have h6 := gap_step hr ht hF
      345743070149339387334387229553604844016812442224655844488352768851
      183966045120253510585099436929486760561257860735483852443583305349
      (9779 * 10 ^ 61) h5 (by decide +kernel)
  have h7 := gap_step hr ht hF
      (15340066577 * 10 ^ 120 +
        790301568865310524479456633883835703540193365387626231291044 * 10 ^ 60 +
        918956656952847368306959101614245942298110981153303581623936)
      (8162278940 * 10 ^ 120 +
        192535865980358275207451532767980042115126578976096081752874 * 10 ^ 60 +
        767689917120402582962606680780543100674947019859289471245081)
      (9030 * 10 ^ 126) h6 (by decide +kernel)
  have h8 := gap_step hr ht hF
      (294749365261266494144 * 10 ^ 240 +
        300456725686832506417558146372452119414862298232451436246825 * 10 ^ 180 +
        419513965675793331924931542745219417201269158702090669733659 * 10 ^ 120 +
        744456354770953044919370916616160212674838509769924189744134 * 10 ^ 60 +
        131311008984528770209007536320742439325074257779316117771927)
      (156832861481211788530 * 10 ^ 240 +
        242062007226424283227586063441595945578204662494744727459106 * 10 ^ 180 +
        525240341591627848358692900730176982170326940309748025009388 * 10 ^ 120 +
        446231709899166088334357934901617715314041024737505355571958 * 10 ^ 60 +
        991416150443312403508909224119512421581541503754778392990975)
      (8407 * 10 ^ 256) h7 (by decide +kernel)
  have h9 := gap_step hr ht hF
      (3309022428949025850608861699678370764891 * 10 ^ 480 +
        286637715246647031442270343765160073733695618326890586709304 * 10 ^ 420 +
        653287625966867894545099850487119338566182172202917040387804 * 10 ^ 360 +
        862484660467349391326240251524793683923988583607246609849274 * 10 ^ 300 +
        370106387716974528549677299286234653688926413857566488123214 * 10 ^ 240 +
        865402513749008633340127407028392512480336924831830443444886 * 10 ^ 180 +
        230407658766194735461576262092974044038219739805547252127145 * 10 ^ 120 +
        264108200006634063529423057188656229731635877261994580749909 * 10 ^ 60 +
        631932783232585564641578510811077355728430975918571798439785)
      (1760694058755903289709679705533855272393 * 10 ^ 480 +
        296084655181834358575882181700394535877884229899773123300856 * 10 ^ 420 +
        173121286585391643392615935328840974353068688120307776189073 * 10 ^ 360 +
        76061089221281319268081438820103370573758780525628473656905 * 10 ^ 300 +
        587181849751706571190148860962728081611411380940274492956320 * 10 ^ 240 +
        145517297437553742702205424836598774804960888122412304984680 * 10 ^ 180 +
        705826772324048853394163893541809384047307715475964415812572 * 10 ^ 120 +
        501663588193400464947300739579902556178780256631573200578951 * 10 ^ 60 +
        5553063885675449756107668802828166707140803590935994948427)
      ((10 ^ 200) ^ 2) h8 (by decide +kernel)
  exact h9

private def Good (n : ℕ) (u v : ℤ) : Prop :=
  0 < v ∧ 5 * v ≤ 3 * u ∧ v ≤ 1000 * 140 ^ n ∧ 13 ^ n * |form u v| ≤ 10 ^ 5 * v ^ 2

private theorem size_index {t : ℤ} (ht : (10 ^ 200) ^ 2 < t) :
    ∃ m : ℕ, 10 ^ 5 * t ≤ 13 ^ (4 * m) ∧ 1000 * 140 ^ (4 * m + 1) ≤ 2 * t ^ 2 := by
  have hex : ∃ m : ℕ, 10 ^ 5 * t < (13 ^ 4 : ℤ) ^ m := pow_unbounded_of_one_lt _ (by norm_num)
  let m := Nat.find hex
  have hlow : 10 ^ 5 * t < (13 ^ 4 : ℤ) ^ m := Nat.find_spec hex
  have hm : m ≠ 0 := by intro h; rw [h, pow_zero] at hlow; omega
  have hh : (13 ^ 4 : ℤ) ^ (m - 1) ≤ 10 ^ 5 * t :=
    le_of_not_gt (Nat.find_min hex (show m - 1 < Nat.find hex from Nat.sub_lt (by omega) one_pos))
  have hh' : (13 : ℤ) ^ (4 * m) ≤ (13 ^ 4 * 10 ^ 5) * t := by
    rw [pow_mul, ← Nat.sub_add_cancel (show 1 ≤ m by omega), pow_succ]; linarith
  refine ⟨m, by rw [pow_mul]; exact hlow.le, ?_⟩
  have h1 : ((140 : ℤ) ^ (4 * m)) ^ 16 ≤ ((13 : ℤ) ^ (4 * m)) ^ 31 := by
    rw [← pow_mul, ← pow_mul, mul_comm (4 * m) 16, mul_comm (4 * m) 31,
      pow_mul (140 : ℤ) 16, pow_mul (13 : ℤ) 31]
    exact pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 140 ^ 16)
      (by norm_num : (140 : ℤ) ^ 16 ≤ 13 ^ 31) (4 * m)
  have h2 := h1.trans (pow_le_pow_left₀ (by positivity) hh' 31)
  have h3 : (1000 * 140 ^ (4 * m + 1) : ℤ) ^ 16 ≤ (2 * t ^ 2) ^ 16 := by
    rw [pow_succ (140 : ℤ) (4 * m), ← mul_assoc, mul_right_comm (1000 : ℤ), mul_pow]
    refine (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℤ) ≤ (1000 * 140) ^ 16)).trans ?_
    rw [mul_pow _ t, ← mul_assoc, mul_pow (2 : ℤ) (t ^ 2), ← pow_mul t, show 2 * 16 = 31 + 1 by rfl,
      pow_succ t 31, ← mul_assoc, mul_right_comm ((2 : ℤ) ^ 16)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (show (1000 * 140 : ℤ) ^ 16 * (13 ^ 4 * 10 ^ 5) ^ 31 ≤ 2 ^ 16 * (10 ^ 200) ^ 2 by
      decide +kernel).trans (mul_le_mul_of_nonneg_left ht.le (by norm_num))
  exact le_of_pow_le_pow_left₀ (by decide : (16 : ℕ) ≠ 0) (by positivity) h3

private theorem det_zero {r t u v : ℤ} {m n : ℕ} (hr : 0 < r) (ht : 1 < t)
    (hF : |form r t| = 1) (hl : 10 ^ 5 * t ≤ 13 ^ (4 * m))
    (hh : 1000 * 140 ^ (4 * m + 1) ≤ 2 * t ^ 2) (hn : 4 * m ≤ n) (hn' : n ≤ 4 * m + 1)
    (h : Good n u v) : r * v = t * u := by
  obtain ⟨hv, hu, hvu, hF'⟩ := h
  have h1 : v ≤ 2 * t ^ 2 := hvu.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 140) hn') (by norm_num)).trans hh)
  have h2 : t * |form u v| ≤ 2 * v ^ 2 := by
    have h3 := hl.trans (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 13) hn)
    linarith only [hF', mul_le_mul_of_nonneg_right h3 (abs_nonneg (form u v)), sq_nonneg v]
  exact close hr ht hF hv hu h1 h2

/-! ### Padé approximants for the positive root -/

private noncomputable def cc (n : ℕ) : ℝ := (9 * (n : ℝ) ^ 2 - 1) / (3 * n)

private noncomputable def pad (v : ℝ → ℝ) (a : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => a
  | 1, x => v x
  | n + 2, x => ((2 * ((n : ℝ) + 1) + 1) * pad v a (n + 1) x +
      cc (n + 1) * x ^ 2 * pad v a n x) / ((n : ℝ) + 2)

private noncomputable abbrev R := pad (fun _ => 1) 1
private noncomputable abbrev Y := pad (fun x => x / 3) 0
private noncomputable def W (n : ℕ) (x : ℝ) := Y (n + 1) x * R n x - Y n x * R (n + 1) x
private noncomputable def z (n : ℕ) (x : ℝ) := Y n x / R n x
private noncomputable def f (n : ℕ) (x : ℝ) :=
  x * (1 - 9 * z n x ^ 2) - 3 * (z n x - z n x ^ 3)

private theorem cc_bound (n : ℕ) : 0 < cc (n + 1) ∧ cc (n + 1) ≤ 3 * ((n : ℝ) + 1) := by
  rw [cc, Nat.cast_add, Nat.cast_one]
  constructor
  · apply div_pos _ (by positivity); nlinarith [show 0 ≤ (n : ℝ) by positivity]
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (n + 1))]; linarith

private theorem W_succ (n : ℕ) (x : ℝ) :
    W (n + 1) x = -(cc (n + 1) / (n + 2)) * x ^ 2 * W n x := by
  unfold W R Y
  simp only [pad]; ring

private theorem W_ne (n : ℕ) {x : ℝ} (hx : 0 < x) : W n x ≠ 0 := by
  induction n with
  | zero => simp [W, R, Y, pad, hx.ne']
  | succ n ih => rw [W_succ]; exact mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (div_ne_zero (cc_bound n).1.ne' (by positivity))) (by positivity)) ih

private theorem W_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    3 * ((n : ℝ) + 1) * |W n x| ≤ x * (3 * x ^ 2) ^ n := by
  induction n with
  | zero => simp [W, R, Y, pad, abs_of_nonneg (by positivity : 0 ≤ x / 3)]; linarith
  | succ n ih =>
    have hc := cc_bound n
    rw [W_succ, abs_mul, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hc.1.le (by positivity)),
      abs_of_nonneg (sq_nonneg x), pow_succ (3 * x ^ 2) n]
    push_cast
    calc
      _ = 3 * cc (n + 1) * x ^ 2 * |W n x| := by field_simp; ring
      _ ≤ 3 * (3 * ((n : ℝ) + 1)) * x ^ 2 * |W n x| := by gcongr; exact hc.2
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right ih (sq_nonneg x)]

private theorem R_pos (n : ℕ) (x : ℝ) : 0 < R n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [R, pad]
  | one => simp [R, pad]
  | more n ih ih' =>
    have := (cc_bound n).1
    unfold R at *
    rw [pad]; positivity

private theorem Y_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Y n x ∧ Y n x ≤ x / 3 * R n x := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [R, Y, pad] using (show 0 ≤ x / 3 by positivity)
  | one => simpa [R, Y, pad] using (show 0 ≤ x / 3 by positivity)
  | more n ih ih' =>
    have hc := (cc_bound n).1
    obtain ⟨hl, hu⟩ := ih
    obtain ⟨hl', hu'⟩ := ih'
    unfold Y R at *
    simp only [pad]
    rw [← mul_div_assoc]
    constructor
    · positivity
    · apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ cc (n + 1) * x ^ 2 by positivity),
        mul_le_mul_of_nonneg_left hu' (show 0 ≤ 2 * ((n : ℝ) + 1) + 1 by positivity)]

private theorem R_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 37) :
    R n x ≤ (741 / 370 : ℝ) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [R, pad]
  | one => norm_num [R, pad]
  | more n ih ih' =>
    have hc := cc_bound n
    unfold R at *
    rw [pad, div_le_iff₀ (by positivity : (0 : ℝ) < n + 2)]
    calc
      _ ≤ (2 * ((n : ℝ) + 1) + 1) * (741 / 370) ^ (n + 1) +
          3 * ((n : ℝ) + 1) * (1 / 37) ^ 2 * (741 / 370) ^ n := by
        have : 0 < pad (fun _ => 1) 1 n x := R_pos _ _
        gcongr; exact hc.2
      _ ≤ _ := by
        rw [pow_succ _ (n + 1), pow_succ _ n]
        have h0 : 0 ≤ (741 / 370 : ℝ) ^ n := by positivity
        linarith only [h0, mul_nonneg (show 0 ≤ (n : ℝ) by positivity) h0]


private noncomputable def D (n : ℕ) : ℝ :=
  ((Nat.factorial (3 * n / 2) : ℝ) * Nat.factorial (n / 4)) /
    ((Nat.factorial n : ℝ) * Nat.factorial (3 * n / 4))

private noncomputable def uP (n : ℕ) : ℝ :=
  (2 * R n (1 / 37) - 4 * Y n (1 / 37)) * (111 ^ n / D n)

private noncomputable def vP (n : ℕ) : ℝ :=
  (R n (1 / 37) + 5 * Y n (1 / 37)) * (111 ^ n / D n)

private theorem D_pos (n : ℕ) : 0 < D n := by unfold D; positivity

private theorem pade_det (n : ℕ) : uP n * vP (n + 1) ≠ uP (n + 1) * vP n := by
  have hh := W_ne n (by norm_num : (0 : ℝ) < 1 / 37)
  have h0 : (111 : ℝ) ^ n / D n ≠ 0 := div_ne_zero (by positivity) (D_pos n).ne'
  have h1 : (111 : ℝ) ^ (n + 1) / D (n + 1) ≠ 0 := div_ne_zero (by positivity) (D_pos _).ne'
  have he := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (14 : ℝ) ≠ 0) hh) h0) h1
  intro h
  apply he
  unfold uP vP at h
  unfold W
  linear_combination h

/-! ### Differential identities and the error bound -/

private theorem cc_next (n : ℕ) :
    ((n : ℝ) + 2) * cc (n + 2) = 3 * (2 * (n + 1) + 1) + (n + 1) * cc (n + 1) := by
  unfold cc
  push_cast
  field_simp
  ring

private theorem pad_deriv (v w : ℝ → ℝ) (a b k : ℝ) (x : ℝ)
    (h₀ : a + x * k * b = v x)
    (h₁ : ∃ d, HasDerivAt v d x ∧ (1 + 3 * x ^ 2) * d =
      3 * x * v x + k * w x - cc 1 * x * a) (n : ℕ) :
    ∃ d e, HasDerivAt (pad v a n) d x ∧ HasDerivAt (pad v a (n + 1)) e x ∧
      x * (1 + 3 * x ^ 2) * d = (3 * n * x ^ 2 + 2 * n + 1) * pad v a n x +
        x * k * pad w b n x - (n + 1) * pad v a (n + 1) x ∧
      (1 + 3 * x ^ 2) * e = 3 * (n + 1) * x * pad v a (n + 1) x +
        k * pad w b (n + 1) x - cc (n + 1) * x * pad v a n x := by
  induction n with
  | zero =>
    obtain ⟨d, hd, he⟩ := h₁
    refine ⟨0, d, ?_, ?_, ?_, ?_⟩
    · simpa only [show pad v a 0 = fun _ => a by funext t; rw [pad]] using hasDerivAt_const x a
    · rwa [show pad v a 1 = v by funext t; rw [pad]]
    · simp only [pad, Nat.cast_zero]; linarith
    · simpa [pad] using he
  | succ n ih =>
    obtain ⟨d, e, hd, he, h, h'⟩ := ih
    have hr := ((he.const_mul (2 * ((n : ℝ) + 1) + 1)).add
      ((((hasDerivAt_id' x).pow 2).const_mul (cc (n + 1))).mul hd)).div_const ((n : ℝ) + 2)
    have hr' : pad v a (n + 1 + 1) = fun t => ((2 * ((n : ℝ) + 1) + 1) * pad v a (n + 1) t +
        cc (n + 1) * t ^ 2 * pad v a n t) / ((n : ℝ) + 2) := by funext t; rw [pad]
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Nat.cast_ofNat, Nat.reduceSub,
      pow_one] at hr
    rw [← hr'] at hr
    refine ⟨e, _, he, hr, ?_, ?_⟩
    · simp only [pad]
      push_cast
      rw [show (n : ℝ) + 1 + 1 = n + 2 by ring, mul_div_cancel₀ _ (by positivity)]
      linear_combination x * h'
    · simp only [pad]
      push_cast
      rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
      field_simp
      linear_combination (2 * ((n : ℝ) + 1) + 1) * h' + cc (n + 1) * x * h +
        (x * pad v a (n + 1) x) * cc_next n

private theorem z_deriv (n : ℕ) (x : ℝ) :
    ∃ d, HasDerivAt (z (n + 1)) d x ∧ (1 + 3 * x ^ 2) * d = 1 / 3 + z (n + 1) x ^ 2 +
      cc (n + 1) * x * W n x / R (n + 1) x ^ 2 := by
  obtain ⟨_, r, _, hr, _, hr'⟩ := pad_deriv (fun _ => 1) (fun t => t / 3) 1 0 (-1) x
    (by ring) ⟨0, hasDerivAt_const x _, by norm_num [cc]; ring⟩ n
  obtain ⟨_, s, _, hs, _, hs'⟩ := pad_deriv (fun t => t / 3) (fun _ => 1) 0 1 (1 / 3) x
    (by ring) ⟨_, (hasDerivAt_id' x).div_const _, by norm_num; ring⟩ n
  have hp := R_pos (n + 1) x
  refine ⟨_, hs.div hr hp.ne', ?_⟩
  unfold z W R Y
  unfold R at hp
  field_simp
  linear_combination 3 * R (n + 1) x * hs' - 3 * Y (n + 1) x * hr'

private theorem f_deriv (n : ℕ) (x : ℝ) :
    ∃ d, HasDerivAt (f (n + 1)) d x ∧ (1 + 3 * x ^ 2) * d =
      (3 * x + 3 * z (n + 1) x) * f (n + 1) x -
      (18 * x * z (n + 1) x + 3 - 9 * z (n + 1) x ^ 2) *
        (cc (n + 1) * x * W n x / R (n + 1) x ^ 2) := by
  obtain ⟨d, hd, he⟩ := z_deriv n x
  have h := ((hasDerivAt_id' x).mul (((hd.pow 2).const_mul 9).const_sub 1)).sub
    ((hd.sub (hd.pow 3)).const_mul 3)
  refine ⟨_, h, ?_⟩
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, f]
  linear_combination -(18 * x * z (n + 1) x + 3 - 9 * z (n + 1) x ^ 2) * he

private theorem R_growth (n : ℕ) (x : ℝ) :
    (2 * (n : ℝ) + 1) * R n x ≤ (n + 1) * R (n + 1) x := by
  cases n with
  | zero => norm_num [R, pad]
  | succ n =>
    have hp := R_pos n x
    have hc := (cc_bound n).1
    unfold R at *
    simp only [pad, Nat.cast_add, Nat.cast_one]
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring, mul_div_cancel₀ _ (by positivity)]
    exact le_add_of_nonneg_right (by positivity)

private theorem R_lower (n : ℕ) (x : ℝ) :
    (199 / 100 : ℝ) ^ (2 * n) ≤ 400 * R n x ^ 2 := by
  have h : (4 : ℝ) ^ n ≤ (4 * n + 1) * R n x ^ 2 := by
    induction n with
    | zero => norm_num [R, pad]
    | succ n ih =>
      have hs := pow_le_pow_left₀ (mul_nonneg (by positivity) (R_pos n x).le) (R_growth n x) 2
      rw [pow_succ]
      push_cast
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (n + 1) ^ 2 by positivity)
      linarith only [mul_le_mul_of_nonneg_left ih (sq_nonneg ((n : ℝ) + 1)),
        mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 4 * (n + 1) + 1 by positivity),
        sq_nonneg (R n x)]
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 100 by norm_num) n
  have h' : (4 * (n : ℝ) + 1) * (199 / 100 : ℝ) ^ (2 * n) ≤ 400 * 4 ^ n := by
    rw [pow_mul]
    calc
      (4 * (n : ℝ) + 1) * ((199 / 100) ^ 2) ^ n ≤
          400 * (1 + 1 / 100) ^ n * ((199 / 100) ^ 2) ^ n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      _ ≤ 400 * 4 ^ n := by rw [mul_assoc, ← mul_pow]; gcongr; norm_num
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 4 * n + 1 by positivity)
  linarith only [h, h']

private noncomputable def err (n : ℕ) : ℝ := (3 / 37 ^ 2 / (199 / 100) ^ 2 : ℝ) ^ n

private theorem W_error (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 37) :
    |cc (n + 1) * x * W n x / R (n + 1) x ^ 2| ≤ 400 * err (n + 1) := by
  have hc := cc_bound n
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hc.1.le, abs_of_nonneg hx,
    abs_of_nonneg (sq_nonneg (R (n + 1) x)), div_le_iff₀ (pow_pos (R_pos _ _) _)]
  calc
    _ ≤ 3 * ((n : ℝ) + 1) * x * |W n x| := by gcongr; exact hc.2
    _ ≤ (3 * x ^ 2) ^ (n + 1) := by
      rw [pow_succ _ n]
      linarith only [mul_le_mul_of_nonneg_left (W_le n hx) hx,
        show 0 ≤ x ^ 2 * (3 * x ^ 2) ^ n by positivity]
    _ ≤ (3 * (1 / 37) ^ 2) ^ (n + 1) := by gcongr
    _ = err (n + 1) * (199 / 100) ^ (2 * (n + 1)) := by
      rw [err, pow_mul, ← mul_pow]; congr 1; norm_num
    _ ≤ _ := by
      rw [mul_comm 400, mul_assoc]
      exact mul_le_mul_of_nonneg_left (R_lower _ _) (by unfold err; positivity)

private theorem z_range (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 37) :
    0 ≤ z n x ∧ z n x ≤ 1 / 111 := by
  have hp := R_pos n x
  exact ⟨div_nonneg (Y_le n hx).1 hp.le,
    (div_le_iff₀ hp).mpr ((Y_le n hx).2.trans (mul_le_mul_of_nonneg_right (by linarith) hp.le))⟩

private theorem f_bound (n : ℕ) : |f n (1 / 37)| ≤ 100 * err n := by
  cases n with
  | zero => norm_num [f, z, Y, R, pad, err]
  | succ n =>
    choose d hd he using f_deriv n
    have hc : Continuous (f (n + 1)) := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
    have h0 : f (n + 1) 0 = 0 := by
      have h := Y_le (n + 1) (le_refl (0 : ℝ))
      simp [f, z, show Y (n + 1) 0 = 0 by linarith [h.1, h.2]]
    have hpos : 0 ≤ err (n + 1) := by unfold err; positivity
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (show (0 : ℝ) ≤ 1 / 37 by norm_num)) hc.abs.continuousOn
    refine (hmax (Set.right_mem_Icc.mpr (by norm_num))).trans ?_
    change |f (n + 1) t| ≤ _
    rcases ht.1.eq_or_lt with e | ht0
    · rw [← e, h0, abs_zero]; positivity
    obtain ⟨x, hx, hs⟩ := exists_hasDerivAt_eq_slope _ d ht0 hc.continuousOn (fun x _ => hd x)
    have hx0 := hx.1.le
    have hx1 := hx.2.le.trans ht.2
    obtain ⟨hz, hz'⟩ := z_range (n + 1) hx0 hx1
    have ha : |3 * x + 3 * z (n + 1) x| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
    have hb : |18 * x * z (n + 1) x + 3 - 9 * z (n + 1) x ^ 2| ≤ 4 := by
      rw [abs_le]; constructor <;> nlinarith
    have hh : |d x| ≤ |f (n + 1) t| + 4 * (400 * err (n + 1)) := by
      calc
        _ ≤ |(1 + 3 * x ^ 2) * d x| := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + 3 * x ^ 2)]
          exact le_mul_of_one_le_left (abs_nonneg _) (by nlinarith)
        _ ≤ _ := by
          rw [he x]
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact (mul_le_mul ha (hmax (show x ∈ Set.Icc 0 (1 / 37) from
              ⟨hx0, hx1⟩)) (abs_nonneg _) zero_le_one).trans (one_mul _).le
          · rw [abs_mul]; exact mul_le_mul hb (W_error n hx0 hx1) (abs_nonneg _) (by norm_num)
    rw [h0, sub_zero, sub_zero, eq_div_iff ht0.ne'] at hs
    have hh' := mul_le_mul hh ht.2 ht0.le (by positivity)
    rw [← abs_of_pos ht0, ← abs_mul, hs, abs_of_pos ht0] at hh'
    linarith

private noncomputable def ratio (m : ℝ) := 3 * (6 * m + 1) * (6 * m + 5) /
  ((4 * m + 1) * (4 * m + 3))

private theorem D_four (m : ℕ) : D (4 * (m + 1)) = ratio m * D (4 * m) := by
  unfold D ratio
  rw [show 3 * (4 * (m + 1)) / 2 = 6 * m + 6 by omega,
    show 4 * (m + 1) / 4 = m + 1 by omega, show 3 * (4 * (m + 1)) / 4 = 3 * m + 3 by omega,
    show 3 * (4 * m) / 2 = 6 * m by omega, show 4 * m / 4 = m by omega,
    show 3 * (4 * m) / 4 = 3 * m by omega, show 4 * (m + 1) = 4 * m + 4 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp
  ring

private theorem D_one (m : ℕ) : D (4 * m + 1) = (6 * m + 1) / (4 * (m : ℝ) + 1) * D (4 * m) := by
  unfold D
  rw [show 3 * (4 * m + 1) / 2 = 6 * m + 1 by omega,
    show (4 * m + 1) / 4 = m by omega, show 3 * (4 * m + 1) / 4 = 3 * m by omega,
    show 3 * (4 * m) / 2 = 6 * m by omega, show 4 * m / 4 = m by omega,
    show 3 * (4 * m) / 4 = 3 * m by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp
  ring

private theorem D_lower_aux (m : ℕ) :
    (27 / 4 : ℝ) ^ m * ((3 * m + 1) / (5 * m + 1)) ≤ D (4 * m) := by
  induction m with
  | zero => norm_num [D]
  | succ m ih =>
    rw [D_four, pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by unfold ratio; positivity))
    push_cast
    rw [← mul_assoc (ratio _), mul_comm (ratio _), mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold ratio
    field_simp
    ring_nf
    linarith only [show 0 ≤ (m : ℝ) by positivity, sq_nonneg (m : ℝ)]

private theorem D_lower {m n : ℕ} (hn : n = 4 * m ∨ n = 4 * m + 1) :
    (161 / 100 : ℝ) ^ n ≤ 2 * D n := by
  have he : (161 / 100 : ℝ) ^ (4 * m) ≤ (27 / 4 : ℝ) ^ m := by
    rw [pow_mul]; gcongr; norm_num
  have hl := D_lower_aux m
  rcases hn with rfl | rfl
  · refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 2)))
    rw [mul_left_comm]
    apply le_mul_of_one_le_right (by positivity)
    field_simp; linarith [show 0 ≤ (m : ℝ) by positivity]
  · rw [D_one, pow_succ]
    refine (mul_le_mul_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ 161 / 100)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
      (by positivity : (0 : ℝ) ≤ (6 * m + 1) / (4 * (m : ℝ) + 1))) (by norm_num : (0 : ℝ) ≤ 2))
    rw [← mul_assoc 2, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    field_simp
    nlinarith [show 0 ≤ (m : ℝ) by positivity]

private noncomputable def scaleP (n : ℕ) := R n (1 / 37) * (111 ^ n / D n)

private theorem scaleP_bound {m n : ℕ} (hn : n = 4 * m ∨ n = 4 * m + 1) :
    scaleP n ≤ 2 * 139 ^ n := by
  unfold scaleP
  rw [← mul_div_assoc, div_le_iff₀ (D_pos _), mul_comm 2, mul_assoc]
  calc
    R n (1 / 37) * 111 ^ n ≤ (741 / 370) ^ n * 111 ^ n :=
      mul_le_mul_of_nonneg_right (R_le _ (by norm_num) (by norm_num)) (by positivity)
    _ ≤ 139 ^ n * (161 / 100) ^ n := by
      rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ ≤ 139 ^ n * (2 * D n) := mul_le_mul_of_nonneg_left (D_lower hn) (by positivity)

private theorem pade_good {m n : ℕ} (hn : n = 4 * m ∨ n = 4 * m + 1) {u v : ℤ}
    (hu : (u : ℝ) = uP n) (hv : (v : ℝ) = vP n) : Good n u v := by
  have hp := R_pos n (1 / 37)
  have hd := D_pos n
  have hsp : 0 < scaleP n := by unfold scaleP; positivity
  have hsu : (u : ℝ) = (2 - 4 * z n (1 / 37)) * scaleP n := by
    rw [hu, uP, z, scaleP]; field_simp
  have hsv : (v : ℝ) = (1 + 5 * z n (1 / 37)) * scaleP n := by
    rw [hv, vP, z, scaleP]; field_simp
  have hs := scaleP_bound hn
  obtain ⟨hz, hz'⟩ := z_range n (by norm_num : (0 : ℝ) ≤ 1 / 37) le_rfl
  have hv' : scaleP n ≤ (v : ℝ) := by rw [hsv]; exact le_mul_of_one_le_left hsp.le (by linarith)
  refine ⟨by exact_mod_cast hsp.trans_le hv', ?_, ?_, ?_⟩
  · have h : 5 * (v : ℝ) ≤ 3 * u := by
      rw [hsu, hsv, ← mul_assoc, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hsp.le; linarith
    exact_mod_cast h
  · have h : (v : ℝ) ≤ 1000 * 140 ^ n := by
      rw [hsv]
      calc
        _ ≤ 2 * (2 * 139 ^ n) := mul_le_mul (by linarith) hs hsp.le (by norm_num)
        _ ≤ _ := by rw [← mul_assoc]; gcongr <;> norm_num
    exact_mod_cast h
  · have hf : (form u v : ℝ) = 37 * f n (1 / 37) * scaleP n ^ 3 := by
      unfold form; push_cast; rw [hsu, hsv, f]; ring
    have he : (13 : ℝ) ^ n * err n * 139 ^ n ≤ 1 := by
      rw [err, ← mul_pow, ← mul_pow]
      exact pow_le_one₀ (by positivity) (by norm_num)
    have h : (13 : ℝ) ^ n * |(form u v : ℝ)| ≤ 10 ^ 5 * (v : ℝ) ^ 2 := by
      rw [hf, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 37),
        abs_of_pos (pow_pos hsp 3), pow_succ _ 2]
      have he0 : 0 ≤ err n := by unfold err; positivity
      calc
        _ ≤ 13 ^ n * (37 * (100 * err n) * ((v : ℝ) ^ 2 * (2 * 139 ^ n))) := by
          gcongr; exact f_bound n
        _ = 7400 * (13 ^ n * err n * 139 ^ n) * (v : ℝ) ^ 2 := by ring
        _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); linarith
    exact_mod_cast h

/-! ### Prime-power counts for the denominator -/

private def steps (n j : ℕ) : ℕ := ∏ i ∈ range j, (3 * (n - i) + 1)

private theorem steps_pos (n j : ℕ) : 0 < steps n j := by
  unfold steps; apply prod_pos; intros; omega

private theorem step_count {n j d r : ℕ} (hj : j ≤ n) (hd : 0 < d) (hr : r < d)
    (he : 3 * r ≡ 3 * n + 1 [MOD d]) :
    j / d + (if r < j % d then 1 else 0) ≤ #{i ∈ range j | d ∣ 3 * (n - i) + 1} := by
  rw [← card_range (j / d + _)]
  apply card_le_card_of_injOn (fun i => r + d * i)
  · intro i hi
    rw [mem_coe, mem_range] at hi
    have hi' : r + d * i < j := by
      have hh := Nat.mod_add_div j d
      split at hi
      · have := Nat.mul_le_mul_left d (show i ≤ j / d by omega); omega
      · have := Nat.mul_le_mul_left d (show i + 1 ≤ j / d by omega)
        rw [Nat.mul_succ] at this; omega
    rw [mem_coe, mem_filter, mem_range]
    refine ⟨hi', ?_⟩
    have h : r + d * i ≡ r [MOD d] := by simp [Nat.ModEq]
    rw [show 3 * (n - (r + d * i)) + 1 = 3 * n + 1 - 3 * (r + d * i) by omega]
    exact (Nat.modEq_iff_dvd' (by omega)).mp ((h.mul_left 3).trans he)
  · intro i hi j hj heq
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel heq)

private theorem floor_ineq (n d : ℕ) :
    2 * ((3 * n / 2) / d + (n / 4) / d) + n / d ≤
      (3 * n) / d + 2 * ((3 * n / 4) / d) := by
  rw [Nat.div_right_comm _ 2, Nat.div_right_comm n 4, Nat.div_right_comm _ 4]
  have he : 3 * (n / d) ≤ 3 * n / d := by
    rcases d.eq_zero_or_pos with rfl | hd
    · simp
    rw [Nat.le_div_iff_mul_le hd, mul_assoc, mul_comm (n / d)]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  omega

private theorem one_power {n k d : ℕ} (hk : k ≤ n) (hd : 0 < d) (hc : Nat.Coprime 3 d) :
    (n - k) / d + (3 * n / 2) / d + (n / 4) / d ≤
      n / d + (3 * n / 4) / d + (if d ≤ k % d + n % d then 1 else 0) +
      #{i ∈ range (n - k) | d ∣ 3 * (n - i) + 1} := by
  obtain ⟨l, hl, hl'⟩ : ∃ l : ℕ, d ≤ 3 * l + 1 ∧ 3 * l + 1 ≤ 2 * d ∧ d ∣ 3 * l + 1 := by
    have h3 := Nat.prime_three.coprime_iff_not_dvd.mp hc
    rcases show d % 3 = 1 ∨ d % 3 = 2 by omega with h | h
    · exact ⟨d / 3, by omega, by omega, by rw [show 3 * (d / 3) + 1 = d by omega]⟩
    · exact ⟨2 * d / 3, by omega, by omega,
        by rw [show 3 * (2 * d / 3) + 1 = 2 * d by omega]; exact dvd_mul_left _ _⟩
  let r := (n % d + d - l) % d
  have he : 3 * r ≡ 3 * n + 1 [MOD d] := by
    have h : r + l ≡ n [MOD d] := by
      refine ((Nat.mod_modEq _ d).add_right l).trans ?_
      rw [Nat.sub_add_cancel (show l ≤ n % d + d by omega)]
      simp [Nat.ModEq]
    have h' := ((h.mul_left 3).add_right 1)
    rw [mul_add, add_assoc] at h'
    exact (show 3 * r ≡ 3 * r + (3 * l + 1) [MOD d] by
      simpa only [add_zero] using
        ((Nat.modEq_zero_iff_dvd.mpr hl'.2).symm.add_left (3 * r))).trans h'
  have hs := step_count (Nat.sub_le n k) hd (show r < d from Nat.mod_lt _ hd) he
  have hf := floor_ineq n d
  have hr : 3 * n / d = 3 * (n / d) + (3 * (n % d)) / d := by
    rw [show 3 * n = d * (3 * (n / d)) + 3 * (n % d) by
      rw [show d * (3 * (n / d)) = 3 * (d * (n / d)) by ring, ← mul_add,
        Nat.div_add_mod], Nat.mul_add_div hd]
  have hr' : 3 * (n % d) / d < 3 := (Nat.div_lt_iff_lt_mul hd).mpr (by
    have := Nat.mod_lt n hd; omega)
  by_cases hh : d ≤ k % d + n % d
  · rw [ite_eq_left hh]; split at hs <;> omega
  rw [ite_eq_right hh]
  by_cases h2 : 3 * (n % d) / d < 2
  · split at hs <;> omega
  rw [Nat.div_lt_iff_lt_mul hd] at h2
  have hkn : n % d = (n - k) % d + k % d := by
    have hm := Nat.add_mod (n - k) k d
    rw [Nat.sub_add_cancel hk] at hm
    by_cases h : (n - k) % d + k % d < d
    · rwa [Nat.mod_eq_of_lt h] at hm
    rw [Nat.mod_eq_sub_mod (le_of_not_gt h), Nat.mod_eq_of_lt
      (show (n - k) % d + k % d - d < d by
        have := Nat.mod_lt (n - k) hd; have := Nat.mod_lt k hd; omega)] at hm
    have := Nat.mod_lt (n - k) hd
    omega
  have hrl : r < (n - k) % d := by
    unfold r
    rw [show n % d + d - l = n % d - l + d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show n % d - l < d by omega)]
    omega
  rw [ite_eq_left hrl] at hs
  omega

private theorem steps_val {n j p b : ℕ} (hp : p.Prime) (hb : 3 * n + 1 < b) :
    (steps n j).factorization p = ∑ r ∈ Ico 1 b, #{i ∈ range j | p ^ r ∣ 3 * (n - i) + 1} := by
  unfold steps
  rw [Nat.factorization_prod (by intros; omega), Finsupp.finsetSum_apply]
  trans ∑ i ∈ range j, ∑ r ∈ Ico 1 b, if p ^ r ∣ 3 * (n - i) + 1 then 1 else 0
  · apply sum_congr rfl
    intro i hi
    rw [Nat.factorization_eq_card_pow_dvd_of_lt (b := b) hp (by omega)
      (lt_trans (by omega) (Nat.lt_pow_self hp.one_lt)), sum_boole, Nat.cast_id]
  · rw [sum_comm]; simp only [sum_boole, Nat.cast_id]

private theorem factorial_val {p b a : ℕ} (hp : p.Prime) (ha : a < b) :
    a.factorial.factorization p = ∑ r ∈ Ico 1 b, a / p ^ r := by
  apply Nat.factorization_factorial hp
  rcases a.eq_zero_or_pos with rfl | h
  · simpa using ha
  exact (Nat.log_lt_self p h.ne').trans ha

private theorem val_away {n k p : ℕ} (hk : k ≤ n) (hp : p.Prime) (hne : p ≠ 3) :
    (n - k).factorial.factorization p + (3 * n / 2).factorial.factorization p +
      (n / 4).factorial.factorization p ≤ n.factorial.factorization p +
      (3 * n / 4).factorial.factorization p + ((n + k).choose k).factorization p +
      (steps n (n - k)).factorization p := by
  let b := 3 * n + 2
  have hb : 3 * n + 1 < b := by unfold b; omega
  have hc : Nat.log p (n + k) < b := by
    by_cases h : n + k = 0
    · rw [h, Nat.log_zero_right]; omega
    exact (Nat.log_lt_self p h).trans (by omega)
  rw [factorial_val hp (show n - k < b by omega), factorial_val hp (show 3 * n / 2 < b by omega),
    factorial_val hp (show n / 4 < b by omega), factorial_val hp (show n < b by omega),
    factorial_val hp (show 3 * n / 4 < b by omega), steps_val hp hb,
    Nat.factorization_choose hp (show k ≤ n + k by omega) hc, Nat.add_sub_cancel]
  have hu := sum_le_sum (s := Ico 1 b) (fun i _ => one_power hk (pow_pos hp.pos i)
    (((Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hne)).pow_right i))
  simpa only [sum_add_distrib, sum_boole, Nat.cast_id] using hu

private theorem val_three {n k : ℕ} (hk : k ≤ n) :
    (n - k).factorial.factorization 3 + (3 * n / 2).factorial.factorization 3 +
      (n / 4).factorial.factorization 3 ≤ n.factorial.factorization 3 +
      (3 * n / 4).factorial.factorization 3 + (k + (n - k) / 2) := by
  let b := 3 * n + 2
  have hb : 3 * n < b := by unfold b; omega
  have h := sum_le_sum (s := Ico 1 b) (fun i _ => floor_ineq n (3 ^ i))
  simp only [sum_add_distrib, ← mul_sum, ← factorial_val Nat.prime_three
    (show 3 * n / 2 < b by omega), ← factorial_val Nat.prime_three (show n / 4 < b by omega),
    ← factorial_val Nat.prime_three (show n < b by omega), ← factorial_val Nat.prime_three hb,
    ← factorial_val Nat.prime_three (show 3 * n / 4 < b by omega),
    Nat.factorization_factorial_mul Nat.prime_three] at h
  have hl : (n - k).factorial.factorization 3 ≤ n.factorial.factorization 3 :=
    (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr
      (Nat.factorial_dvd_factorial (Nat.sub_le _ _)) 3
  omega

private theorem coefficient_dvd {n k : ℕ} (hk : k ≤ n) :
    (n - k).factorial * (3 * n / 2).factorial * (n / 4).factorial ∣
      n.factorial * (3 * n / 4).factorial * (n + k).choose k * steps n (n - k) *
        3 ^ (k + (n - k) / 2) := by
  have hc : 0 < (n + k).choose k := Nat.choose_pos (by omega)
  have hs := steps_pos n (n - k)
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · repeat rw [Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases h : p = 3
    · subst p; rw [Nat.prime_three.factorization_self]; have := val_three hk; omega
    · have := val_away hk hp h; omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

/-! ### Finite-sum representation and integrality -/

private noncomputable def C (n k : ℕ) : ℝ :=
  if k ≤ n then ((n + k).choose k : ℝ) * steps n (n - k) / (n - k).factorial else 0

private theorem C_eq {n k : ℕ} (hk : k ≤ n) :
    C n k = ((n + k).factorial : ℝ) * steps n (n - k) /
      (n.factorial * (k.factorial : ℝ) * (n - k).factorial) := by
  rw [C, ite_eq_left hk, ← Nat.add_choose_mul_factorial_mul_factorial n k]
  push_cast
  field_simp

private theorem steps_succ {n k : ℕ} (h : k ≤ n) :
    steps (n + 1) (n + 1 - k) = (3 * (n + 1) + 1) * steps n (n - k) := by
  unfold steps
  rw [show n + 1 - k = n - k + 1 by omega, prod_range_succ']
  simp [mul_comm]

private theorem C_raise {n k : ℕ} (hk : k ≤ n) :
    ((n : ℝ) + 1) * (n + 1 - k) * C (n + 1) k = (n + k + 1) * (3 * n + 4) * C n k := by
  rw [C_eq (by omega : k ≤ n + 1), C_eq hk, steps_succ hk, show n + 1 - k = n - k + 1 by omega,
    show n + 1 + k = n + k + 1 by omega, Nat.factorial_succ (n + k), Nat.factorial_succ n,
    Nat.factorial_succ (n - k)]
  push_cast [Nat.cast_sub hk]
  have hh : 0 ≤ (n : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hk)
  field_simp
  ring

private noncomputable def prev (n k : ℕ) : ℝ := if k = 0 then 0 else C n (k - 1)

private theorem C_shift {n k : ℕ} (hk : k ≤ n) :
    ((n : ℝ) + k) * (n + 1 - k) * prev n k = k * (3 * k + 1) * C n k := by
  cases k with
  | zero => simp [prev]
  | succ k =>
    have hs : steps n (n - k) = steps n (n - (k + 1)) * (3 * (k + 1) + 1) := by
      unfold steps
      rw [show n - k = n - (k + 1) + 1 by omega, prod_range_succ,
        show n - (n - (k + 1)) = k + 1 by omega]
    rw [prev, ite_eq_right (by omega : k + 1 ≠ 0), Nat.add_sub_cancel, C_eq (by omega : k ≤ n),
      C_eq hk, hs, show n - k = n - (k + 1) + 1 by omega, Nat.factorial_succ (n - (k + 1)),
      Nat.factorial_succ k, ← Nat.add_assoc n k 1, Nat.factorial_succ (n + k)]
    push_cast [Nat.cast_sub hk]
    have hh : 0 ≤ (n : ℝ) - (k + 1) := sub_nonneg.mpr (by exact_mod_cast hk)
    field_simp
    ring

private theorem C_lower {n k : ℕ} (hk : k ≤ n + 1) :
    ((n : ℝ) + 1 + k) * (3 * (n + 1) + 1) * C n k =
      (n + 1) * (n + 1 - k) * C (n + 1) k := by
  rcases hk.eq_or_lt with rfl | h
  · rw [C, ite_eq_right (by omega : ¬n + 1 ≤ n)]; push_cast; ring
  · linear_combination -(C_raise (show k ≤ n by omega))

private theorem C_rec {n k : ℕ} (hk : k ≤ n + 1) :
    ((n : ℝ) + 2) * C (n + 2) k = (2 * (n + 1) + 1) *
      (2 * prev (n + 1) k + 3 * C (n + 1) k) - 3 * cc (n + 1) * C n k := by
  have h1 := C_raise hk
  have h2 := C_shift hk
  have h3 := C_lower hk
  push_cast at h1 h2
  have h4 : 3 * cc (n + 1) = (3 * ((n : ℝ) + 1) - 1) * (3 * (n + 1) + 1) / (n + 1) := by
    rw [cc]; push_cast; field_simp; ring
  have hh : 0 < (n : ℝ) + 1 + 1 - k := by have : (k : ℝ) ≤ n + 1 := by exact_mod_cast hk
                                          linarith
  rw [h4]
  field_simp
  apply mul_left_cancel₀ (show ((n : ℝ) + 1 + k) * (n + 1 + 1 - k) ≠ 0 by positivity)
  linear_combination ((n : ℝ) + 1) * (n + 1 + k) * h1 -
    2 * (n + 1) * (2 * (n + 1) + 1) * h2 + (3 * (n + 1) - 1) * (n + 1 + 1 - k) * h3

private theorem C_diag (n : ℕ) :
    ((n : ℝ) + 1) * C (n + 1) (n + 1) = 2 * (2 * n + 1) * C n n := by
  rw [C_eq le_rfl, C_eq le_rfl, Nat.sub_self, Nat.sub_self,
    show n + 1 + (n + 1) = n + n + 2 by omega]
  simp only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    steps, range_zero, prod_empty]
  field_simp
  ring

private noncomputable def δ : ℂ := (Real.sqrt 3 : ℂ) * Complex.I
private noncomputable def A : ℂ := 3 * ((37 - δ) / 2)

private theorem δ_sq : δ ^ 2 = -3 := by
  rw [δ, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private noncomputable def term (n k : ℕ) : ℂ := C n k * δ ^ (n - k) * A ^ k
private noncomputable def lag (n k : ℕ) : ℂ := if k = 0 then 0 else term n (k - 1)
private noncomputable def polySum (n : ℕ) : ℂ := ∑ k ∈ range (n + 1), term n k

private theorem term_eq_zero {n k : ℕ} (hk : n < k) : term n k = 0 := by
  simp [term, C, not_le.mpr hk]

private theorem term_shift (n k : ℕ) :
    A * lag n k = prev n k * δ ^ (n + 1 - k) * A ^ k := by
  cases k with
  | zero => simp [lag, prev]
  | succ k => simp [lag, prev, term, pow_succ]; ring

private theorem term_rec {n k : ℕ} (hk : k ≤ n + 2) :
    ((n : ℂ) + 2) * term (n + 2) k = (2 * (n + 1) + 1) *
      (2 * (A * lag (n + 1) k) + 3 * (δ * term (n + 1) k)) +
      9 * (cc (n + 1) : ℂ) * term n k := by
  rw [term_shift]
  rcases hk.eq_or_lt with rfl | h
  · have hd := congrArg Complex.ofReal (C_diag (n + 1))
    push_cast at hd
    rw [term_eq_zero (by omega : n + 1 < n + 2), term_eq_zero (by omega : n < n + 2)]
    simp only [prev, Nat.succ_ne_zero, ite_false, show n + 2 - 1 = n + 1 by omega,
      Nat.sub_self, term, pow_zero]
    linear_combination A ^ (n + 2) * hd
  · have hc := congrArg Complex.ofReal (C_rec (show k ≤ n + 1 by omega))
    push_cast at hc
    have h1 : δ * term (n + 1) k = C (n + 1) k * δ ^ (n + 2 - k) * A ^ k := by
      rw [term, show n + 2 - k = n + 1 - k + 1 by omega, pow_succ]; ring
    have h2 : -3 * term n k = C n k * δ ^ (n + 2 - k) * A ^ k := by
      by_cases hh : k ≤ n
      · rw [term, show n + 2 - k = n - k + 2 by omega, pow_add, δ_sq]; ring
      · simp [term, C, hh]
    rw [h1, term]
    linear_combination δ ^ (n + 2 - k) * A ^ k * hc + 3 * (cc (n + 1) : ℂ) * h2

private theorem polySum_rec (n : ℕ) :
    ((n : ℂ) + 2) * polySum (n + 2) = (2 * (n + 1) + 1) * 111 * polySum (n + 1) +
      9 * (cc (n + 1) : ℂ) * polySum n := by
  have h1 : ∑ k ∈ range (n + 3), lag (n + 1) k = polySum (n + 1) := by
    rw [sum_range_succ']; simp [lag, polySum]
  have h2 : ∑ k ∈ range (n + 3), term (n + 1) k = polySum (n + 1) := by
    rw [sum_range_succ, term_eq_zero (by omega : n + 1 < n + 2), add_zero]; rfl
  have h3 : ∑ k ∈ range (n + 3), term n k = polySum n := by
    rw [sum_range_succ, sum_range_succ, term_eq_zero (by omega : n < n + 2),
      term_eq_zero (by omega : n < n + 1), add_zero, add_zero]; rfl
  have hs := sum_congr (s₁ := range (n + 3)) rfl (fun k hk => term_rec (n := n)
    (k := k) (by rw [mem_range] at hk; omega))
  simp only [sum_add_distrib, ← mul_sum, h1, h2, h3] at hs
  rw [polySum, hs]
  unfold A; ring

private noncomputable def targetP (n : ℕ) : ℂ :=
  111 ^ n * ((R n (1 / 37) : ℂ) + δ * Y n (1 / 37))

private theorem targetP_rec (n : ℕ) :
    ((n : ℂ) + 2) * targetP (n + 2) = (2 * (n + 1) + 1) * 111 * targetP (n + 1) +
      9 * (cc (n + 1) : ℂ) * targetP n := by
  unfold targetP R Y
  simp only [pad]
  push_cast
  have h : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
  field_simp
  ring

private theorem polySum_eq (n : ℕ) : polySum n = targetP n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [polySum, term, C, steps, targetP, R, Y, pad]
  | one =>
    norm_num [polySum, term, C, steps, targetP, R, Y, pad, A, sum_range_succ, Nat.choose]
    ring
  | more n ih ih' =>
    apply mul_left_cancel₀ (show (n : ℂ) + 2 ≠ 0 by exact_mod_cast (show n + 2 ≠ 0 by omega))
    rw [polySum_rec, targetP_rec, ih, ih']

private def InOrder (z : ℂ) := ∃ a b : ℤ, z = a + b * ((δ - 1) / 2)

private theorem InOrder.add {z w : ℂ} (hz : InOrder z) (hw : InOrder w) : InOrder (z + w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a + c, b + d, by push_cast; ring⟩

private theorem InOrder.mul {z w : ℂ} (hz : InOrder z) (hw : InOrder w) : InOrder (z * w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  refine ⟨a * c - b * d, a * d + b * c - b * d, ?_⟩
  push_cast
  linear_combination (b : ℂ) * d / 4 * δ_sq

private theorem InOrder.pow {z : ℂ} (hz : InOrder z) (k : ℕ) : InOrder (z ^ k) := by
  induction k with
  | zero => exact ⟨1, 0, by simp⟩
  | succ k ih => rw [pow_succ]; exact ih.mul hz

private theorem scaled_integral {n k : ℕ} (hk : k ≤ n) :
    InOrder ((C n k : ℂ) * 3 ^ (k + (n - k) / 2) / D n) := by
  obtain ⟨a, ha⟩ := coefficient_dvd hk
  have he : C n k * 3 ^ (k + (n - k) / 2) / D n = (a : ℝ) := by
    rw [C, ite_eq_left hk, D]
    field_simp
    have h := congrArg (Nat.cast : ℕ → ℝ) ha
    push_cast at h
    linear_combination h
  have hh := congrArg Complex.ofReal he
  push_cast at hh
  rw [hh]
  exact ⟨a, 0, by simp⟩

private theorem term_integral {n k : ℕ} (hk : k ≤ n) : InOrder (term n k / D n) := by
  have hδ : InOrder δ := ⟨1, 2, by push_cast; ring⟩
  have hA : InOrder ((37 - δ) / 2) := ⟨18, -1, by push_cast; ring⟩
  have hm : InOrder (-1) := ⟨-1, 0, by simp⟩
  have he : δ ^ (n - k) = 3 ^ ((n - k) / 2) * (-1) ^ ((n - k) / 2) * δ ^ ((n - k) % 2) := by
    rw [← mul_pow, show (3 : ℂ) * -1 = δ ^ 2 by rw [δ_sq]; ring, ← pow_mul, ← pow_add,
      Nat.div_add_mod]
  rw [term, he, A, mul_pow (3 : ℂ)]
  convert ((scaled_integral hk).mul (hm.pow ((n - k) / 2))).mul
    ((hδ.pow ((n - k) % 2)).mul (hA.pow k)) using 1
  rw [pow_add]; ring

private theorem pade_integral (n : ℕ) : ∃ u v : ℤ, (u : ℝ) = uP n ∧ (v : ℝ) = vP n := by
  have h : InOrder (targetP n / D n) := by
    rw [← polySum_eq, polySum, sum_div]
    exact sum_induction _ _ (fun _ _ => InOrder.add) ⟨0, 0, by simp⟩
      (fun i hi => term_integral (Nat.le_of_lt_succ (mem_range.mp hi)))
  obtain ⟨a, b, hab⟩ := h
  rw [targetP, δ] at hab
  have he := congrArg Complex.re hab
  have hi := congrArg Complex.im hab
  have hp₁ : ((111 : ℂ) ^ n).re = (111 : ℝ) ^ n := by
    rw [← Complex.ofReal_re ((111 : ℝ) ^ n)]; push_cast; rfl
  have hp₂ : ((111 : ℂ) ^ n).im = 0 := by
    rw [show (111 : ℂ) ^ n = ((111 : ℝ) ^ n : ℝ) by push_cast; rfl, Complex.ofReal_im]
  have h₁ : 111 ^ n * R n (1 / 37) * D n / (D n * D n) = (a : ℝ) + b * (-1 / 2) := by
    simpa [hp₁, hp₂, Complex.div_re, Complex.normSq_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im] using he
  have h₂ : 111 ^ n * (Real.sqrt 3 * Y n (1 / 37)) * D n / (D n * D n) =
      (b : ℝ) * (Real.sqrt 3 / 2) := by
    simpa [hp₁, hp₂, Complex.div_im, Complex.normSq_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im] using hi
  have hp := D_pos n
  have hs : 0 < Real.sqrt 3 := by positivity
  have hR : R n (1 / 37) * (111 ^ n / D n) = (a : ℝ) - b / 2 := by
    field_simp at h₁ ⊢
    linarith only [h₁]
  have hY : Y n (1 / 37) * (111 ^ n / D n) = (b : ℝ) / 2 := by
    field_simp at h₂ ⊢
    linarith only [h₂]
  refine ⟨2 * a - 3 * b, a + 2 * b, ?_, ?_⟩ <;> simp only [uP, vP] <;> push_cast <;> linarith

private theorem approximants (m : ℕ) :
    ∃ u v u' v' : ℤ, Good (4 * m) u v ∧ Good (4 * m + 1) u' v' ∧ u * v' ≠ u' * v := by
  obtain ⟨u, v, hu, hv⟩ := pade_integral (4 * m)
  obtain ⟨u', v', hu', hv'⟩ := pade_integral (4 * m + 1)
  refine ⟨u, v, u', v', pade_good (Or.inl rfl) hu hv, pade_good (Or.inr rfl) hu' hv', ?_⟩
  intro he
  apply pade_det (4 * m)
  rw [← hu, ← hv, ← hu', ← hv']
  exact_mod_cast he

private theorem very_large {r t : ℤ} (hr : 0 < r) (ht : (10 ^ 200) ^ 2 < t)
    (hF : |form r t| = 1) : False := by
  obtain ⟨m, hl, hh⟩ := size_index ht
  obtain ⟨u, v, u', v', h, h', hd⟩ := approximants m
  have ht1 : 1 < t := by omega
  have he := det_zero hr ht1 hF hl hh le_rfl (by omega) h
  have he' := det_zero hr ht1 hF hl hh (by omega) le_rfl h'
  apply hd
  apply mul_left_cancel₀ (show t ≠ 0 by omega)
  linear_combination v * he' - v' * he

private theorem small {r t : ℤ} (hr : 0 < r) (ht : 0 < t) (hF : |form r t| = 1) :
    r = 2 ∧ t = 1 := by
  rcases (show t = 1 ∨ 1 < t by omega) with rfl | ht'
  · have h2 : 2 ≤ r := by have := lower hr ht hF; omega
    have h3 : r < 3 := by
      by_contra! hr3
      have h := le_trans (le_abs_self _) hF.le
      unfold form at h
      nlinarith [show 9 ≤ r ^ 2 by nlinarith, mul_le_mul_of_nonneg_right
        (show 9 ≤ r ^ 2 by nlinarith) hr.le]
    exact ⟨by omega, rfl⟩
  · exact (very_large hr (large hr ht' hF) hF).elim

private theorem opposite {r s : ℤ} (hs : (0 < r ∧ s < 0) ∨ (r < 0 ∧ 0 < s))
    (hF : r ^ 3 - 3 * r * s ^ 2 + s ^ 3 = 1) : 3 * r * s * (r - s) = -18 := by
  rcases hs with ⟨hr, hs⟩ | ⟨hr, hs⟩
  · have h' : form r (-s) = 1 := by unfold form; linear_combination hF
    obtain ⟨rfl, h1⟩ := small hr (by omega : 0 < -s) (by simp [h'])
    obtain rfl : s = -1 := by omega
    norm_num
  · have h' : form (-r) s = -1 := by unfold form; linear_combination -hF
    obtain ⟨h2, rfl⟩ := small (by omega : 0 < -r) hs (by simp [h'])
    obtain rfl : r = -2 := by omega
    norm_num at hF

private theorem cyclic {r s : ℤ} (hF : r ^ 3 - 3 * r * s ^ 2 + s ^ 3 = 1) :
    3 * r * s * (r - s) = 0 ∨ 3 * r * s * (r - s) = -18 := by
  by_cases h : r = 0 ∨ s = 0 ∨ r = s
  · rcases h with h | h | h <;> left <;> simp [h]
  right
  by_cases h1 : (0 < r ∧ s < 0) ∨ (r < 0 ∧ 0 < s)
  · exact opposite h1 hF
  by_cases h2 : (0 < -s ∧ r - s < 0) ∨ (-s < 0 ∧ 0 < r - s)
  · have hh := opposite h2 (by linear_combination hF)
    linear_combination hh
  have h3 : (0 < s - r ∧ -r < 0) ∨ (s - r < 0 ∧ 0 < -r) := by omega
  have hh := opposite h3 (by linear_combination hF)
  linear_combination hh

end Thue

private theorem ne_one_mod_three {X W p : ℕ} (hp : 2 ≤ p)
    (h : 1 + X + X ^ 2 = W ^ p) : X % 3 ≠ 1 := by
  intro h31
  obtain ⟨t, ht⟩ : ∃ t, X = 3 * t + 1 := ⟨X / 3, by omega⟩
  have h3d : 3 ∣ W ^ p := ⟨3 * t ^ 2 + 3 * t + 1, by rw [← h, ht]; ring⟩
  have h9 : 3 ^ 2 ∣ W ^ p :=
    (pow_dvd_pow 3 hp).trans (pow_dvd_pow_of_dvd (Nat.prime_three.dvd_of_dvd_pow h3d) p)
  exact not_nine_dvd_one_add_add_sq X (h ▸ h9)

private theorem five_le_of_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    5 ≤ p := by
  have := hp.two_le
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  omega

/-- `X ^ 2 + X + 1 = 3 W ^ p` for an odd prime `p` forces `X = 1`. -/
private theorem sq_add_self_add_one_eq_three_mul_pow {X W p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : 1 + X + X ^ 2 = 3 * W ^ p) : X = 1 := by
  obtain ⟨t, rfl, hW⟩ := eq_of_one_add_add_sq_eq_three_mul h
  by_contra ht
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  by_cases hp3 : p = 3
  · subst hp3
    have hW0 : W ≠ 0 := by rintro rfl; simp at hW
    exact fermatLastTheoremThree t W (t + 1) ht0 hW0 (by omega) (by rw [← hW]; ring)
  · exact Eisenstein.three_sq_add_three_add_one_ne_pow hp (five_le_of_prime hp hp2 hp3)
      (by omega) hW

/-! ### Squares -/

namespace OddPell

private def w (x : ℤ) : Zsqrtd (x * (x - 1)) := ⟨2 * x - 1, 2⟩

private def P (x : ℤ) (j : ℕ) : ℤ := (w x ^ j).re + (x - 1) * (w x ^ j).im

private def Q (x : ℤ) (j : ℕ) : ℤ := (w x ^ j).re + x * (w x ^ j).im

private theorem next (x : ℤ) (j : ℕ) :
    P x (j + 1) = (2 * x - 1) * P x j + 2 * (x - 1) * Q x j ∧
    Q x (j + 1) = 2 * x * P x j + (2 * x - 1) * Q x j := by
  simp only [P, Q, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul, w]
  constructor <;> ring

private theorem recP (x : ℤ) (j : ℕ) :
    P x (j + 2) = (4 * x - 2) * P x (j + 1) - P x j := by
  rw [(next x (j + 1)).1, (next x j).1, (next x j).2]; ring

private theorem pos (x : ℤ) (hx : 2 ≤ x) (j : ℕ) :
    4 * j + 1 ≤ P x j ∧ 1 ≤ Q x j := by
  induction j with
  | zero => simp [P, Q]
  | succ j ih =>
    rw [(next x j).1, (next x j).2]; push_cast
    constructor <;> nlinarith [ih.1, ih.2, show 0 ≤ (j : ℤ) by positivity]

private theorem descend {x u v : ℤ} (hx : 2 ≤ x) (hu : 1 < u) (hv : 1 ≤ v)
    (h : x * u ^ 2 - (x - 1) * v ^ 2 = 1) :
    let r := (2 * x - 1) * u - 2 * (x - 1) * v
    let s := (2 * x - 1) * v - 2 * x * u
    1 ≤ r ∧ r < u ∧ 1 ≤ s ∧ x * r ^ 2 - (x - 1) * s ^ 2 = 1 := by
  intro r s
  have huv : u < v := by
    by_contra! hle
    have hh : v ^ 2 ≤ u ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ x - 1 by omega)]
  let d := v - u
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hr : r = u - 2 * (x - 1) * d := by dsimp [r, d]; ring
  have he : u * r = (x - 1) * d ^ 2 + 1 := by dsimp [r, d]; linear_combination h
  have hr0 : 0 < r := pos_of_mul_pos_right
    (by rw [he]; have : 0 < x - 1 := by omega
        positivity) (by omega : 0 ≤ u)
  have hru : r < u := by nlinarith [mul_pos (by omega : 0 < x - 1) (by omega : 0 < d)]
  have hrd : r < d := by
    have h1 : 1 + 2 * (x - 1) * d ≤ u := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ d by omega)
    have h3 := mul_pos (by omega : 0 < x - 1) (by positivity : 0 < d ^ 2)
    exact lt_of_mul_lt_mul_left (by nlinarith only [he, h2, h3, hd] : u * r < u * d) (by omega)
  have hs : s = d - r := by dsimp [r, s, d]; ring
  refine ⟨by omega, hru, by omega, ?_⟩
  dsimp [r, s]; linear_combination h

private theorem orbit {x u v : ℤ} (hx : 2 ≤ x) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (h : x * u ^ 2 - (x - 1) * v ^ 2 = 1) : ∃ j, u = P x j ∧ v = Q x j := by
  rcases hu.eq_or_lt with h1 | h1
  · subst u
    have hv1 : v = 1 := by
      have : (x - 1) * (v ^ 2 - 1) = 0 := by linear_combination -h
      have := (mul_eq_zero.mp this).resolve_left (by omega); nlinarith
    exact ⟨0, by simp [P], by simp [Q, hv1]⟩
  · obtain ⟨hr, hlt, hs, he⟩ := descend hx h1 hv h
    obtain ⟨j, hj, hk⟩ := orbit hx hr hs he
    refine ⟨j + 1, ?_, ?_⟩
    · rw [(next x j).1, ← hj, ← hk]; ring
    · rw [(next x j).2, ← hj, ← hk]; ring
termination_by u.toNat
decreasing_by omega

private theorem divides (x : ℤ) (j k : ℕ) : P x j ∣ P x (j + (2 * j + 1) * k) := by
  have hi : P x j ∣ (w x ^ (2 * j + 1)).im := by
    refine ⟨2 * Q x j, ?_⟩
    rw [pow_succ, mul_comm 2 j, pow_mul, sq]
    simp only [P, Q, Zsqrtd.re_mul, Zsqrtd.im_mul, w]; ring
  have hk : P x j ∣ ((w x ^ (2 * j + 1)) ^ k).im := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Zsqrtd.im_mul]
      exact dvd_add (dvd_mul_of_dvd_right hi _) (dvd_mul_of_dvd_left ih _)
  obtain ⟨a, ha⟩ := hk
  refine ⟨((w x ^ (2 * j + 1)) ^ k).re + (x - 1) * Q x j * a, ?_⟩
  unfold P at ha ⊢
  rw [pow_add, pow_mul, Zsqrtd.re_mul, Zsqrtd.im_mul, ha]
  unfold Q; ring

private theorem first_order (x : ℤ) (j : ℕ) :
    ∃ r : ℤ, 3 * (-1) ^ j * P x j = (2 * j + 1) * (3 - 2 * j * (j + 1) * x) + x ^ 2 * r := by
  induction j using Nat.twoStepInduction with
  | zero => exact ⟨0, by simp [P]⟩
  | one => exact ⟨0, by simp [P, w]; ring⟩
  | more j h0 h1 =>
    obtain ⟨r, hr⟩ := h0
    obtain ⟨s, hs⟩ := h1
    refine ⟨(2 - 4 * x) * s - r + 8 * (2 * (j + 1) + 1) * (j + 1) * (j + 2), ?_⟩
    push_cast at hs ⊢
    rw [recP, pow_succ, pow_succ]
    rw [pow_succ] at hs
    linear_combination (2 - 4 * x) * hs - hr


private theorem constant_term (x : ℤ) (j : ℕ) : x ∣ (-1) ^ j * P x j - (2 * j + 1) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [P]
  | one => exact ⟨-4, by simp [P, w]; ring⟩
  | more j h0 h1 =>
    obtain ⟨r, hr⟩ := h0
    obtain ⟨s, hs⟩ := h1
    refine ⟨(2 - 4 * x) * s - r - 4 * (2 * (j + 1) + 1), ?_⟩
    push_cast at hs ⊢
    rw [recP, pow_succ, pow_succ]
    rw [pow_succ] at hs
    linear_combination (2 - 4 * x) * hs - hr

private theorem big_divisor {x d : ℤ} {p k : ℕ} (hp : p.Prime) (hd : (p : ℤ) < d)
    (hx : d ∣ x ^ k) (hg : ∀ q : ℤ, q ∣ d → q ∣ x → q ∣ (p : ℤ)) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ^ 2 ∣ d := by
  have hq (a : ℤ) (ha : 1 < a) (had : a ∣ d) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ a := by
    obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd (show a.natAbs ≠ 1 by omega)
    have hqa' : (q : ℤ) ∣ a := Int.natAbs_dvd_natAbs.mp (by simpa using hqa)
    have hqd := hqa'.trans had
    have hqx : (q : ℤ) ∣ x := by
      have := Int.natAbs_dvd_natAbs.mpr (hqd.trans hx)
      rw [Int.natAbs_natCast, Int.natAbs_pow] at this
      exact Int.natAbs_dvd_natAbs.mp (by simpa using hq.dvd_of_dvd_pow this)
    have heq := (Nat.dvd_prime hp).mp (Int.ofNat_dvd.mp (hg q hqd hqx))
    obtain rfl := heq.resolve_left hq.ne_one
    exact ⟨hqx, hqa'⟩
  have hp' : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  obtain ⟨hpx, c, hc⟩ := hq d (by omega) (dvd_refl _)
  have hc1 : 1 < c := by nlinarith
  have hpc := (hq c hc1 ⟨p, by rw [hc, mul_comm]⟩).2
  exact ⟨hpx, by rw [hc, sq]; exact mul_dvd_mul_left _ hpc⟩

private theorem divides_index (x : ℤ) {i j : ℕ} (h : 2 * i + 1 ∣ 2 * j + 1) :
    P x i ∣ P x j := by
  obtain ⟨m, hm⟩ := h
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, mul_add] at hm; omega
  · have hj : j = i + (2 * i + 1) * k := by rw [hk] at hm; nlinarith
    rw [hj]; exact divides x i k

private theorem prime_three {x : ℤ} {j k p : ℕ} (hx : 2 ≤ x) (he : P x j = x ^ k)
    (hp : p.Prime) (hpj : p ∣ 2 * j + 1) : p = 3 := by
  have hp2 : p ≠ 2 := by rintro rfl; omega
  obtain ⟨i, rfl⟩ := hp.odd_of_ne_two hp2
  have hix : P x i ∣ x ^ k := he ▸ divides_index x hpj
  have hpi : ((2 * i + 1 : ℕ) : ℤ) < P x i := by have := (pos x hx i).1; have := hp.two_le; omega
  obtain ⟨hpx, hpd⟩ := big_divisor hp hpi hix (by
    intro q hq hqx
    push_cast
    have hd := hqx.trans (constant_term x i)
    exact (dvd_sub_right (dvd_mul_of_dvd_right hq _)).mp hd)
  obtain ⟨r, hr⟩ := first_order x i
  generalize hn : 2 * i + 1 = p at hp hpx hpd ⊢
  rw [show (2 * (i : ℤ) + 1) = (p : ℤ) by omega] at hr
  obtain ⟨d, hd⟩ := hpd
  obtain ⟨w, hw⟩ := hpx
  rw [hd, hw] at hr
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp3 : (p : ℤ) ∣ 3 := by
    refine ⟨3 * (-1) ^ i * d + 2 * i * (i + 1) * w - w ^ 2 * r, ?_⟩
    apply mul_left_cancel₀ hp0
    linear_combination -hr
  exact ((Nat.dvd_prime Nat.prime_three).mp (by exact_mod_cast hp3 : p ∣ 3)).resolve_left hp.ne_one

private theorem no_nine {x : ℤ} {j k : ℕ} (hx : 2 ≤ x) (he : P x j = x ^ k)
    (h9 : 9 ∣ 2 * j + 1) : False := by
  have h4 : P x 4 ∣ x ^ k := he ▸ divides_index (i := 4) x h9
  let d := 4 * x * (4 * x - 3) ^ 2 - 3
  have hfac : P x 4 = (4 * x - 3) * d := by
    norm_num [recP, P, w, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul, d]; ring
  have hd : (3 : ℤ) < d := by
    have h1 : 1 ≤ (4 * x - 3) ^ 2 := by nlinarith
    dsimp [d]; nlinarith
  have hdx : d ∣ x ^ k := dvd_trans (by rw [hfac]; exact dvd_mul_left _ _) h4
  obtain ⟨h3x, h9d⟩ := big_divisor Nat.prime_three (by simpa : ((3 : ℕ) : ℤ) < d) hdx (by
    intro q hq hqx
    have hqd : q ∣ 4 * x * (4 * x - 3) ^ 2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqx _) _
    exact (dvd_sub_right hqd).mp hq)
  norm_num at h3x h9d
  have hp : (3 : ℤ) ∣ 4 * x - 3 := dvd_sub (dvd_mul_of_dvd_right h3x _) (dvd_refl _)
  have h9' : (9 : ℤ) ∣ 4 * x * (4 * x - 3) ^ 2 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hp 2) _
  have hh : (9 : ℤ) ∣ 3 := (dvd_sub_right h9').mp h9d
  norm_num at hh

private theorem no_power {x : ℤ} {j k : ℕ} (hx : 2 ≤ x) (hk : 3 ≤ k)
    (he : P x j = x ^ k) : False := by
  have h3 : 4 * x - 3 < x ^ k := by
    have h2 : 4 ≤ x ^ 2 := by nlinarith
    have h3 := pow_le_pow_right₀ (show 1 ≤ x by omega) hk
    nlinarith
  have hj : 1 < j := by
    by_contra! hj
    interval_cases j <;> norm_num [P, w] at he <;> linarith
  obtain ⟨p, hp, hpj⟩ := Nat.exists_prime_and_dvd (show 2 * j + 1 ≠ 1 by omega)
  obtain rfl := prime_three hx he hp hpj
  obtain ⟨m, hm⟩ := hpj
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain rfl := prime_three hx he hq (by rw [hm]; exact dvd_mul_of_dvd_right hqm _)
  exact no_nine hx he (by omega)

end OddPell

/-- Ljunggren's theorem for odd exponents `n ≥ 7`: `S x n` is not a square. -/
private theorem sq_ne_of_odd_of_seven_le {x y n : ℕ} (hx : 2 ≤ x) (hn : 7 ≤ n) (hodd : Odd n)
    (h : S x n = y ^ 2) : False := by
  obtain ⟨k, rfl⟩ := hodd
  have h' : ((S x (2 * k + 1) : ℕ) : ℤ) = ((y ^ 2 : ℕ) : ℤ) := by rw [h]
  push_cast [S] at h'
  have he : (x : ℤ) * ((x : ℤ) ^ k) ^ 2 - (x - 1 : ℤ) * (y : ℤ) ^ 2 = 1 := by
    rw [← h', mul_comm ((x : ℤ) - 1), geom_sum_mul]; ring
  have hx' : (2 : ℤ) ≤ x := by exact_mod_cast hx
  have hu : (1 : ℤ) ≤ (x : ℤ) ^ k := one_le_pow₀ (by omega)
  have hy : (1 : ℤ) ≤ y := by
    have h1 := one_add_le_S x (by omega : 2 ≤ 2 * k + 1)
    by_contra! h0
    have : y = 0 := by omega
    rw [this, zero_pow two_ne_zero] at h; omega
  obtain ⟨j, hj, -⟩ := OddPell.orbit hx' hu hy he
  exact OddPell.no_power hx' (by omega) hj.symm

/-- `S x n` with `n ≥ 3` odd is a square only for `x = 3`, `n = 5`. -/
private theorem sq_solutions_odd {x y n : ℕ} (hx : 2 ≤ x) (hn : 3 ≤ n) (hodd : Odd n)
    (h : S x n = y ^ 2) : x = 3 ∧ n = 5 := by
  obtain ⟨j, rfl⟩ := hodd
  rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | hj
  · exfalso
    rw [show 2 * 1 + 1 = 3 by norm_num] at h
    simp only [S, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      zero_add] at h
    have h1 : x < y := by nlinarith
    have h2 : y < x + 1 := by nlinarith
    omega
  · refine ⟨?_, rfl⟩
    rw [show 2 * 2 + 1 = 5 by norm_num] at h
    simp only [S, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      zero_add] at h
    by_contra hne
    rcases (show x = 2 ∨ 4 ≤ x by omega) with rfl | hx4
    · norm_num at h
      have : y ≤ 6 := by nlinarith
      interval_cases y <;> omega
    · have h1 : 2 * x ^ 2 + x < 2 * y := by nlinarith
      have h2 : 2 * y < 2 * x ^ 2 + x + 1 := by nlinarith
      omega
  · exact (sq_ne_of_odd_of_seven_le hx (by omega) ⟨j, rfl⟩ h).elim

/-- Nagell's theorem for squares and `4 ∣ n`. -/
private theorem sq_four_dvd {x y n : ℕ} (hx : 2 ≤ x) (hn : 0 < n) (h4 : 4 ∣ n)
    (h : S x n = y ^ 2) : x = 7 ∧ n = 4 := by
  obtain ⟨k, rfl⟩ := h4
  have hk : 0 < k := by omega
  rw [show 4 * k = (2 * k) * 2 by ring, S_mul, S_two] at h
  have hg := gcd_S_dvd (by omega : 1 ≤ x) (2 * k) 2
  rw [S_two] at hg
  have hsq : x ^ (2 * k) = (x ^ k) ^ 2 := by ring
  have hXk : 2 ≤ x ^ k := le_trans hx (Nat.le_self_pow (by omega) x)
  have hnsq : ∀ b : ℕ, 1 + x ^ (2 * k) ≠ b ^ 2 := by
    intro b hb
    rw [hsq] at hb
    have h1 : x ^ k < b := by nlinarith
    have h2 : b < x ^ k + 1 := by nlinarith
    omega
  rcases pow_or_prime_mul_pow Nat.prime_two hg (hsq ▸ not_four_dvd_one_add_sq (x ^ k)) h with
    ⟨b, hb⟩ | ⟨s, hs⟩
  · exact absurd hb (hnsq b)
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | hko
  · -- `x ^ (2 k)` is a fourth power.
    exfalso
    have hj0 : 0 < j := by omega
    have hq := quartic_add_one (a := ((x ^ j : ℕ) : ℤ)) (b := (s : ℤ)) (by
      have : x ^ (2 * k) = (x ^ j) ^ 4 := by rw [hj]; ring
      rw [this] at hs
      exact_mod_cast (by omega : (x ^ j) ^ 4 + 1 = 2 * s ^ 2))
    have hxj : 2 ≤ x ^ j := le_trans hx (Nat.le_self_pow (by omega) x)
    have : ((x ^ j : ℕ) : ℤ) ^ 2 ≥ 4 := by
      have : ((x ^ j : ℕ) : ℤ) ≥ 2 := by exact_mod_cast hxj
      nlinarith
    omega
  · -- `k` is odd: `2 S x (2 k)` is a square and `1 + x ^ k` is twice a square.
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have hdvd : s ∣ y := by
      rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← h, hs]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    obtain ⟨w, rfl⟩ := hdvd
    have hw : S x k * (2 * (1 + x ^ k)) = w ^ 2 := by
      have h' : S x (2 * k) * 2 * s ^ 2 = w ^ 2 * s ^ 2 := by rw [mul_assoc, ← hs, h]; ring
      have h'' : S x (2 * k) * 2 = w ^ 2 :=
        Nat.eq_of_mul_eq_mul_right (by positivity) h'
      rw [show 2 * k = k * 2 by ring, S_mul, S_two] at h''
      rw [← h'']; ring
    have hcop : Nat.Coprime (S x k) (2 * (1 + x ^ k)) := by
      refine Nat.Coprime.mul_right ?_ (coprime_S_one_add_pow (by omega) hko)
      exact Nat.coprime_two_right.mpr (odd_S hko)
    obtain ⟨v, hv⟩ := eq_pow_of_mul_eq_pow_of_coprime hcop hw
    have hve : Even v := by
      rw [← Nat.even_pow' two_ne_zero, ← hv]; exact even_two_mul _
    obtain ⟨u, rfl⟩ := hve
    have hu : x ^ k + 1 = 2 * u ^ 2 := by
      have : 2 * (1 + x ^ k) = 2 * (2 * u ^ 2) := by rw [hv]; ring
      omega
    have hs' : (x ^ k) ^ 2 + 1 = 2 * s ^ 2 := by rw [← hsq]; omega
    rcases pell_pair hu hs' with h1 | h7
    · omega
    · obtain ⟨rfl, rfl⟩ := (Nat.Prime.pow_eq_iff (p := 7) (by norm_num)).mp h7
      exact ⟨rfl, rfl⟩

private theorem sq_solutions {x y n : ℕ} (hx : 2 ≤ x) (hn : 3 ≤ n) (h : S x n = y ^ 2) :
    (x = 3 ∧ y = 11 ∧ n = 5) ∨ (x = 7 ∧ y = 20 ∧ n = 4) := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
  · rcases Nat.even_or_odd m with ⟨j, hj⟩ | hmodd
    · obtain ⟨rfl, rfl⟩ := sq_four_dvd hx (by omega) ⟨j, by omega⟩ h
      have h400 : y ^ 2 = 20 ^ 2 := by rw [← h]; norm_num [S, Finset.sum_range_succ]
      exact Or.inr ⟨rfl, Nat.pow_left_injective two_ne_zero h400, rfl⟩
    · exfalso
      have hm3 : 3 ≤ m := by obtain ⟨j, rfl⟩ := hmodd; omega
      rw [show n = m * 2 by omega, S_mul, S_two] at h
      have hcop := coprime_S_one_add_pow (by omega : 1 ≤ x) hmodd
      obtain ⟨b, hb⟩ := eq_pow_of_mul_eq_pow_of_coprime hcop h
      obtain ⟨a, ha⟩ := eq_pow_of_mul_eq_pow_of_coprime hcop.symm (by rw [mul_comm]; exact h)
      obtain ⟨rfl, rfl⟩ := sq_solutions_odd hx hm3 hmodd ha
      have hb' : b ^ 2 = 244 := by rw [← hb]; norm_num
      have hb15 : b ≤ 15 := by nlinarith
      interval_cases b <;> omega
  · obtain ⟨rfl, rfl⟩ := sq_solutions_odd hx hn hodd h
    have h121 : y ^ 2 = 11 ^ 2 := by rw [← h]; norm_num [S, Finset.sum_range_succ]
    exact Or.inl ⟨rfl, Nat.pow_left_injective two_ne_zero h121, rfl⟩

/-! ### Exponents divisible by three or four -/

private theorem three_dvd_solutions {x y n q : ℕ} (hx : 2 ≤ x) (hn : 0 < n) (h3 : 3 ∣ n)
    (hq : 2 ≤ q) (h : S x n = y ^ q) : x = 18 ∧ y = 7 ∧ n = 3 ∧ q = 3 := by
  obtain ⟨r, hr⟩ := Nat.minFac_dvd q
  have hp : q.minFac.Prime := Nat.minFac_prime (by omega)
  generalize q.minFac = p at hr hp
  subst hr
  rw [pow_mul'] at h
  by_cases hp2 : p = 2
  · exfalso
    subst hp2
    rcases sq_solutions hx (by omega) h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> omega
  obtain ⟨k, rfl⟩ := h3
  have hk : 0 < k := by omega
  rw [show 3 * k = k * 3 by ring, S_mul, S_three] at h
  have hg := gcd_S_dvd (by omega : 1 ≤ x) k 3
  rw [S_three] at hg
  have hXk : 2 ≤ x ^ k := le_trans hx (Nat.le_self_pow (by omega) x)
  rcases pow_or_prime_mul_pow Nat.prime_three hg (not_nine_dvd_one_add_add_sq _) h with
    ⟨W, hW⟩ | ⟨W, hW⟩
  · have hmod := ne_one_mod_three hp.two_le hW
    by_cases hp3 : p = 3
    · subst hp3
      obtain ⟨u, v, hf, huv⟩ := Eisenstein.thue_reduce hmod hW
      have := Thue.cyclic hf
      have hX : x ^ k = 18 := by omega
      obtain ⟨rfl, rfl⟩ := eq_of_pow_eq_eighteen hX
      have h7 : (y ^ r) ^ 3 = 7 ^ 3 := by rw [← h]; norm_num [S]
      obtain ⟨rfl, rfl⟩ := eq_of_pow_eq_seven (Nat.pow_left_injective (by norm_num) h7)
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact absurd hW (Eisenstein.no_prime_pow hp (five_le_of_prime hp hp2 hp3) (by omega) hmod)
  · have := sq_add_self_add_one_eq_three_mul_pow hp hp2 hW
    omega

private theorem four_dvd_solutions {x y n q : ℕ} (hx : 2 ≤ x) (hn : 0 < n) (h4 : 4 ∣ n)
    (hq : 2 ≤ q) (h : S x n = y ^ q) : x = 7 ∧ y = 20 ∧ n = 4 ∧ q = 2 := by
  obtain ⟨r, hr⟩ := Nat.minFac_dvd q
  have hp : q.minFac.Prime := Nat.minFac_prime (by omega)
  generalize q.minFac = p at hr hp
  subst hr
  rw [pow_mul'] at h
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨rfl, rfl⟩ := sq_four_dvd hx hn h4 h
    have h20 : (y ^ r) ^ 2 = 20 ^ 2 := by rw [← h]; norm_num [S, Finset.sum_range_succ]
    obtain ⟨rfl, rfl⟩ := eq_of_pow_eq_twenty (Nat.pow_left_injective two_ne_zero h20)
    exact ⟨rfl, rfl, rfl, rfl⟩
  exfalso
  obtain ⟨k, rfl⟩ := h4
  have hk : 0 < k := by omega
  rw [show 4 * k = (2 * k) * 2 by ring, S_mul, S_two] at h
  have hg := gcd_S_dvd (by omega : 1 ≤ x) (2 * k) 2
  rw [S_two] at hg
  have hsq : x ^ (2 * k) = (x ^ k) ^ 2 := by ring
  have hXk : 2 ≤ x ^ k := le_trans hx (Nat.le_self_pow (by omega) x)
  rw [hsq] at h hg
  rcases pow_or_prime_mul_pow Nat.prime_two hg (not_four_dvd_one_add_sq _) h with
    ⟨W, hW⟩ | ⟨W, hW⟩
  · exact sq_add_one_ne_pow hp hp2 (by omega) hW
  · have := Gaussian.eq_one hp hp2 hW
    omega

/-! ### Cubes -/

open NagellLjunggren NagellLjunggren.Cubic

section Cubes

variable {a b : ℤ} {A B : ℝ}

private instance instCubicCommMonoid : CommMonoid (Cubic a b) := cubicCommMonoid

private theorem mul_scalar (x y : Cubic a b) (hc : (y.c : ZMod 3) = 1)
    (hp : (y.p : ZMod 3) = 0) (hq : (y.q : ZMod 3) = 0) :
    ((x * y).c : ZMod 3) = x.c ∧ ((x * y).p : ZMod 3) = x.p ∧ ((x * y).q : ZMod 3) = x.q := by
  change ((x.c * y.c + a * b * (x.p * y.q + x.q * y.p) : ℤ) : ZMod 3) = x.c ∧
    ((x.c * y.p + x.p * y.c + b * x.q * y.q : ℤ) : ZMod 3) = x.p ∧
    ((x.c * y.q + x.q * y.c + a * x.p * y.p : ℤ) : ZMod 3) = x.q
  push_cast
  simp [hc, hp, hq]

private theorem short_unit (hA : A ^ 3 = a) (hB : B ^ 3 = b) (hAB : B ≤ A)
    (hB₁ : 1 ≤ B) (hab : a = b + 1) (ha : 9 ≤ a) (x : (Cubic a b)ˣ)
    (hlo : 1 ≤ realValue A B hA hB x)
    (hi : realValue A B hA hB x ≤ 4 * a ∧ (x.val.p : ZMod 3) = -1 ∨
       realValue A B hA hB x ≤ 7 * a ∧ (x.val.p : ZMod 3) = 0 ∧
       (x.val.q : ZMod 3) = 1) : False := by
  let c : ℝ := x.val.c
  let P := A ^ 2 * B
  let Q := A * B ^ 2
  let p : ℝ := x.val.p * P
  let q : ℝ := x.val.q * Q
  have ha' : (9 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (b : ℝ) = a - 1 := by exact_mod_cast (by omega : b = a - 1)
  have hP : (b : ℝ) ≤ P := by
    rw [← hB, show B ^ 3 = B ^ 2 * B by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hAB _) (by linarith)
  have hQ : (b : ℝ) ≤ Q := by
    rw [← hB, show B ^ 3 = B * B ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hAB (sq_nonneg B)
  change 1 ≤ c + p + q at hlo
  have hN : (Cubic.norm x.val : ℝ) ≤ 1 := by
    have h := Int.isUnit_eq_one_or (x.isUnit.map (normHom (a := a) (b := b)))
    change Cubic.norm x.val = 1 ∨ Cubic.norm x.val = -1 at h
    exact_mod_cast (by omega : Cubic.norm x.val ≤ 1)
  have hn : (c + p + q) * ((c - p) ^ 2 + (p - q) ^ 2 + (q - c) ^ 2) =
      2 * (Cubic.norm x.val : ℝ) := norm_identity hA hB _
  have hs : (c - p) ^ 2 + (p - q) ^ 2 + (q - c) ^ 2 ≤ 2 := by
    nlinarith only [hn, hN, mul_nonneg (sub_nonneg.mpr hlo)
      (show 0 ≤ (c - p) ^ 2 + (p - q) ^ 2 + (q - c) ^ 2 by positivity)]
  have hc : -2 ≤ c - p ∧ c - p ≤ 2 := by
    constructor <;> nlinarith only [hs, sq_nonneg (p - q), sq_nonneg (q - c)]
  have hq : -2 ≤ p - q ∧ p - q ≤ 2 := by
    constructor <;> nlinarith only [hs, sq_nonneg (c - p), sq_nonneg (q - c)]
  have hp : 0 ≤ x.val.p := by
    by_contra! hn
    have hp' : (x.val.p : ℝ) ≤ -1 := by exact_mod_cast (by omega : x.val.p ≤ -1)
    have : p ≤ -1 * P := mul_le_mul_of_nonneg_right hp' (by linarith)
    linarith
  rcases hi with ⟨hu, hm⟩ | ⟨hu, hm, hm'⟩
  · change c + p + q ≤ 4 * a at hu
    have h2 : 2 ≤ x.val.p := by
      by_contra! hlt
      interval_cases x.val.p <;> revert hm <;> decide
    have : 2 * P ≤ p := mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (by linarith)
    linarith
  · change c + p + q ≤ 7 * a at hu
    have h3 : x.val.p < 3 := by
      by_contra! h3
      have : 3 * P ≤ p := mul_le_mul_of_nonneg_right (by exact_mod_cast h3) (by linarith)
      linarith
    have hp0 : x.val.p = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd x.val.p 3).mp hm
      norm_num at this; omega
    have hp' : p = 0 := by simp [p, hp0]
    have hq0 : x.val.q ≠ 0 := by intro he; simp [he] at hm'
    rcases (show x.val.q ≤ -1 ∨ 1 ≤ x.val.q by omega) with h | h
    · have : q ≤ -1 * Q := mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
      linarith
    · have : 1 * Q ≤ q := mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
      linarith

private theorem scalar_pow {T : (Cubic a b)ˣ}
    (hc : (T.val.c : ZMod 3) = 1) (hp : (T.val.p : ZMod 3) = 0)
    (hq : (T.val.q : ZMod 3) = 0) (k : ℕ) :
    (((T ^ k).val.c : ZMod 3) = 1 ∧ ((T ^ k).val.p : ZMod 3) = 0 ∧
      ((T ^ k).val.q : ZMod 3) = 0) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ⟨by change ((1 : ℤ) : ZMod 3) = 1; simp,
      by change ((0 : ℤ) : ZMod 3) = 0; simp, by change ((0 : ℤ) : ZMod 3) = 0; simp⟩
  | succ k ih =>
    rw [pow_succ, Units.val_mul]
    obtain ⟨h₁, h₂, h₃⟩ := mul_scalar (T ^ k).val T.val hc hp hq
    exact ⟨h₁.trans ih.1, h₂.trans ih.2.1, h₃.trans ih.2.2⟩

private theorem scale {G : Type} [Group G] (E : G →* ℝ) (R T : G)
    (hR : 0 < E R) (hT : 1 < E T) (ha : (0 : ℝ) < a) (hhi : E T ≤ 28 * (a : ℝ) ^ 2) :
    ∃ z : ℤ, (1 ≤ E (R * T ^ z) ∧ E (R * T ^ z) ≤ 4 * a) ∨
      (1 ≤ E (R * T ^ z)⁻¹ ∧ E (R * T ^ z)⁻¹ ≤ 7 * a) := by
  obtain ⟨j, hj, hj'⟩ := exists_mem_Ico_zpow (show 0 < 7 * a * E R by positivity) hT
  refine ⟨-j, ?_⟩
  rw [map_inv, map_mul, map_zpow, zpow_neg, ← div_eq_mul_inv]
  rw [zpow_add_one₀ (by linarith : E T ≠ 0)] at hj'
  have hp := zpow_pos (lt_trans zero_lt_one hT) j
  rcases le_or_gt 1 (E R / E T ^ j) with he | he
  · left
    refine ⟨he, (div_le_iff₀ hp).mpr ?_⟩
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 7 * a by positivity)
    linarith only [hj', mul_le_mul_of_nonneg_left hhi hp.le]
  · right
    rw [inv_div]
    exact ⟨(one_le_div hR).mpr ((div_lt_iff₀ hp).mp he |>.trans_eq (one_mul _) |>.le),
      (div_le_iff₀ hR).mpr hj⟩

private theorem no_thue_three {U V : ℤ} (ha : 9 ≤ a) (hab : a = b + 1)
    (h : a * U ^ 3 - b * V ^ 3 = 1) (ha3 : (a : ZMod 3) = 0)
    (hU : (U : ZMod 3) = 0) (hV : (V : ZMod 3) = 1) : False := by
  let x : Cubic a b := ⟨a * U - b * V, U - V, U - V⟩
  let s : Cubic a b := ⟨1, -3, 3⟩
  have hx : Cubic.norm x = 1 := by
    dsimp [Cubic.norm, x]
    linear_combination (a - b) ^ 2 * h + ((a - b) + 1) * (by omega : a - b = 1)
  have hs : Cubic.norm s = 1 := by dsimp [s, Cubic.norm]; rw [hab]; ring
  let R := unit x hx
  let T := (unit s hs)⁻¹
  let A := (a : ℝ) ^ (1 / 3 : ℝ)
  let B := (b : ℝ) ^ (1 / 3 : ℝ)
  have root (v : ℤ) (hv : 1 ≤ v) : ((v : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = v := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast (by omega : 0 ≤ v))]; norm_num
  have hA : A ^ 3 = a := root a (by omega)
  have hB : B ^ 3 = b := root b (by omega)
  have hB₁ : 1 ≤ B := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ b)) (by norm_num)
  have hAB : B ≤ A := (by decide : Odd 3).pow_le_pow.mp
    (by rw [hA, hB]; exact_mod_cast (by omega : b ≤ a))
  let E := (realValue A B hA hB).comp (Units.coeHom _)
  have hR : 0 < E R := by
    let c : ℝ := x.c
    let p : ℝ := x.p * (A ^ 2 * B)
    let q : ℝ := x.q * (A * B ^ 2)
    have eq : (c + p + q) * ((c - p) ^ 2 + (p - q) ^ 2 + (q - c) ^ 2) = 2 := by
      simpa only [hx, Int.cast_one, mul_one] using norm_identity hA hB x
    change 0 < c + p + q
    by_contra! hneg
    linarith [mul_nonpos_of_nonpos_of_nonneg hneg
      (show 0 ≤ (c - p) ^ 2 + (p - q) ^ 2 + (q - c) ^ 2 by positivity)]
  have ha' : (9 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (b : ℝ) = a - 1 := by exact_mod_cast (by omega : b = a - 1)
  have hT : 1 < E T ∧ E T ≤ 28 * (a : ℝ) ^ 2 := by
    have hP : A ^ 2 * B ≤ a := by rw [← hA, pow_succ A 2]; gcongr
    have hQ : A * B ^ 2 ≤ a := by rw [← hA, pow_succ' A 2]; gcongr
    have eq : E T = (1 + 9 * (a : ℝ) * b) + (9 * b + 3) * (A ^ 2 * B) +
        (9 * a - 3) * (A * B ^ 2) := by
      change ((1 ^ 2 - a * b * -3 * 3 : ℤ) : ℝ) + ((b * 3 ^ 2 - 1 * -3 : ℤ) : ℝ) * _ +
        ((a * (-3) ^ 2 - 1 * 3 : ℤ) : ℝ) * _ = _
      push_cast; ring
    rw [eq]
    constructor
    · have h₁ : 0 < A := by linarith
      have h₂ : 0 < B := by linarith
      have hb₁ : (0 : ℝ) < b := by linarith
      have h₃ : (0 : ℝ) < 9 * a - 3 := by linarith
      linarith only [show (0 : ℝ) < 9 * a * b by positivity,
        show (0 : ℝ) < (9 * b + 3) * (A ^ 2 * B) by positivity,
        mul_pos h₃ (show 0 < A * B ^ 2 by positivity)]
    · nlinarith only [ha', hb', mul_le_mul_of_nonneg_left hP (by linarith : (0 : ℝ) ≤ 9 * b + 3),
        mul_le_mul_of_nonneg_left hQ (by linarith : (0 : ℝ) ≤ 9 * a - 3),
        congrArg (fun t : ℝ => t * a) hb']
  have hTz (z : ℤ) : ((T ^ z).val.c : ZMod 3) = 1 ∧ ((T ^ z).val.p : ZMod 3) = 0 ∧
      ((T ^ z).val.q : ZMod 3) = 0 := by
    cases z with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast]
      apply scalar_pow <;> simp [T, unit, s, show (3 : ZMod 3) = 0 from rfl,
        show (9 : ZMod 3) = 0 by decide]
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow]
      apply scalar_pow <;> simp [T, unit, s, show (3 : ZMod 3) = 0 from rfl]
  have hb3 : (b : ZMod 3) = -1 := by rw [show b = a - 1 by omega]; simp [ha3]
  obtain ⟨z, ⟨hl, hu⟩ | ⟨hl, hu⟩⟩ := scale E R T hR hT.1 (by linarith : (0 : ℝ) < a) hT.2
  · apply short_unit hA hB hAB hB₁ hab ha (R * T ^ z) hl
    refine Or.inl ⟨hu, ?_⟩
    obtain ⟨hc, hp, hq⟩ := hTz z
    rw [Units.val_mul, (mul_scalar R.val (T ^ z).val hc hp hq).2.1]
    simp [R, unit, x, hU, hV]
  · apply short_unit hA hB hAB hB₁ hab ha (R * T ^ z)⁻¹ hl
    refine Or.inr ⟨hu, ?_⟩
    obtain ⟨hc, hp, hq⟩ := hTz (-z)
    obtain ⟨-, hp', hq'⟩ := mul_scalar (R⁻¹).val (T ^ (-z)).val hc hp hq
    rw [mul_inv_rev, ← zpow_neg, mul_comm, Units.val_mul, hp', hq']
    simp [R, unit, x, hU, hV, ha3, hb3]

end Cubes

private theorem cube_one_mod_six {x y n : ℕ} (hx : 2 ≤ x) (hn : 7 ≤ n) (h6 : n % 6 = 1)
    (h9 : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 4 ∨ x % 9 = 7 ∨ x % 9 = 8)
    (h : S x n = y ^ 3) : False := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 1 := ⟨n / 6, by omega⟩
  let U := (x : ℤ) ^ (2 * k)
  have hEq : (x : ℤ) * U ^ 3 - (x - 1 : ℤ) * (y : ℤ) ^ 3 = 1 := by
    have h' : ((S x (6 * k + 1) : ℕ) : ℤ) = ((y ^ 3 : ℕ) : ℤ) := by rw [h]
    push_cast [S] at h'
    rw [← h', mul_comm ((x : ℤ) - 1), geom_sum_mul]
    unfold U; ring
  have hy : ((y : ℤ) : ZMod 3) = 1 := by
    by_cases h1 : x % 3 = 1
    · have hd : 3 ∣ x - 1 := by omega
      have he := (S_modEq (by omega : 1 ≤ x) (6 * k + 1)).of_dvd hd
      rw [h] at he
      have hc := (ZMod.natCast_eq_natCast_iff' _ _ 3).mpr he
      push_cast at hc ⊢
      rw [show (6 : ZMod 3) = 0 by decide, zero_mul, zero_add] at hc
      generalize (y : ZMod 3) = Y at hc ⊢
      revert Y; decide
    · have hc := congrArg (fun t : ℤ => (t : ZMod 3)) hEq
      have hX : (x : ZMod 3) ≠ 1 := by
        intro he
        exact h1 (by simpa using (ZMod.natCast_eq_natCast_iff' x 1 3).mp (by simp [he]))
      have hp : (x : ZMod 3) * ((U : ZMod 3) ^ 3) = x := by
        unfold U; push_cast
        rw [← pow_mul, show 2 * k * 3 = 2 * (k * 3) by ring, pow_mul]
        generalize (x : ZMod 3) = X at hX ⊢
        have : X = 0 ∨ X ^ 2 = 1 := by revert X; decide
        rcases this with rfl | h <;> simp [*]
      push_cast at hc ⊢
      rw [hp] at hc
      generalize (y : ZMod 3) = Y at hc ⊢
      generalize (x : ZMod 3) = X at hc hX
      revert X Y; decide
  by_cases h0 : (x : ZMod 3) = 0
  · have h3 := (ZMod.natCast_eq_zero_iff x 3).mp h0
    refine no_thue_three (by omega) (by omega) hEq (by simpa using h0) ?_ hy
    simp [U, h0, zero_pow (by omega : 2 * k ≠ 0)]
  · have hU : (U : ZMod 3) = 1 := by
      have h2 : (x : ZMod 3) ^ 2 = 1 := by generalize (x : ZMod 3) = X at h0 ⊢; revert X; decide
      simp [U, pow_mul, h2]
    have he := eq_of_succ_mul_cube_sub_mul_cube_eq_one (by omega) (by omega) hEq hU hy
    rw [← he] at hEq
    have hu : (1 : ℤ) < U := one_lt_pow₀ (by omega) (by omega)
    have : (1 : ℤ) < U ^ 3 := one_lt_pow₀ hu (by decide)
    linarith

private theorem cube_solutions_one_mod_six' {x y n : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hn : 7 ≤ n) (h6 : n % 6 = 1) (h : S x n = y ^ 3) : False := by
  by_cases h9 : x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 5 ∨ x % 9 = 6
  · refine nagell_ljunggren_cube_no_solution n (by omega) x y (by omega) ?_
    have h' : ((S x n : ℕ) : ℤ) = ((y ^ 3 : ℕ) : ℤ) := by rw [h]
    push_cast [S] at h'
    rw [← h', mul_comm, geom_sum_mul]
  by_cases h5 : 5 ∣ n
  · exact nagell_ljunggren_cube_of_five_dvd x y n hx hy (by omega) h5
      (by rw [← h, S, Nat.geomSum_eq hx])
  exact cube_one_mod_six hx hn h6 (by omega) h

private theorem cube_solutions {x y n : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (h6 : n % 6 ≠ 5) (h : S x n = y ^ 3) : x = 18 ∧ y = 7 ∧ n = 3 := by
  by_cases h3 : 3 ∣ n
  · obtain ⟨h1, h2, h3, -⟩ := three_dvd_solutions hx (by omega) h3 (by norm_num) h
    exact ⟨h1, h2, h3⟩
  by_cases h4 : 4 ∣ n
  · obtain ⟨-, -, -, h⟩ := four_dvd_solutions hx (by omega) h4 (by norm_num) h
    omega
  exfalso
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨j, hj⟩
  · -- `n = 2 m` with `m` odd and prime to three: `1 + x ^ m` would be a cube.
    have hmodd : Odd m := by
      rcases Nat.even_or_odd m with ⟨j, hj⟩ | hmo
      · exact absurd ⟨j, by omega⟩ h4
      · exact hmo
    have hm3 : ¬ 3 ∣ m := fun ⟨c, hc⟩ => h3 ⟨2 * c, by omega⟩
    rw [show n = m * 2 by omega, S_mul, S_two] at h
    obtain ⟨W, hW⟩ := eq_pow_of_mul_eq_pow_of_coprime
      (coprime_S_one_add_pow (by omega : 1 ≤ x) hmodd) h
    have hℓ : m.minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨s, hs⟩ := Nat.minFac_dvd m
    generalize m.minFac = ℓ at hℓ hs
    have hℓ2 : ℓ ≠ 2 := by
      rintro rfl; exact (Nat.not_even_iff_odd.mpr hmodd) ⟨s, by omega⟩
    have hℓ3 : ℓ ≠ 3 := by rintro rfl; exact hm3 ⟨s, hs⟩
    have hxm : 0 < x ^ m := by positivity
    have hW1 : 1 ≤ W := by
      rcases Nat.eq_zero_or_pos W with rfl | hW0
      · simp at hW
      · exact hW0
    have hprod : (W - 1) * (1 + W + W ^ 2) = (x ^ s) ^ ℓ := by
      rw [← pow_mul, mul_comm s ℓ, ← hs]
      obtain ⟨V, rfl⟩ : ∃ V, W = V + 1 := ⟨W - 1, by omega⟩
      have : V * (1 + (V + 1) + (V + 1) ^ 2) + 1 = (V + 1) ^ 3 := by ring
      simp only [Nat.add_sub_cancel]
      omega
    have hg : Nat.gcd (W - 1) (1 + W + W ^ 2) ∣ 3 := by
      have he : 1 + W + W ^ 2 = (W - 1) * (W + 2) + 3 := by
        obtain ⟨V, rfl⟩ : ∃ V, W = V + 1 := ⟨W - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      have h2 : Nat.gcd (W - 1) (1 + W + W ^ 2) ∣ (W - 1) * (W + 2) + 3 := by
        rw [← he]; exact Nat.gcd_dvd_right _ _
      exact (Nat.dvd_add_right ((Nat.gcd_dvd_left _ _).mul_right _)).mp h2
    rcases pow_or_prime_mul_pow Nat.prime_three hg (not_nine_dvd_one_add_add_sq W) hprod with
      ⟨V, hV⟩ | ⟨V, hV⟩
    · exact Eisenstein.no_prime_pow hℓ (five_le_of_prime hℓ hℓ2 hℓ3) hW1
        (ne_one_mod_three hℓ.two_le hV) hV
    · have := sq_add_self_add_one_eq_three_mul_pow hℓ hℓ2 hV
      subst this
      omega
  · have h7 : 7 ≤ n := by
      by_contra hlt
      interval_cases n <;> omega
    exact cube_solutions_one_mod_six' hx hy h7 (by omega) h

end NagellLjunggrenSolutions

open NagellLjunggrenSolutions in
/-- **The Nagell–Ljunggren equation in natural numbers (Bugeaud–Mihăilescu).** Let $x, y, n, q$
be natural numbers with $x \ge 2$, $y \ge 2$, $n \ge 3$ and $q \ge 2$ such that
$(x^n - 1)/(x - 1) = y^q$. If $q = 2$, or $3 \mid n$, or $4 \mid n$, or $q = 3$ and
$n \not\equiv 5 \pmod 6$, then $(x, y, n, q)$ is one of $(3, 11, 5, 2)$, $(7, 20, 4, 2)$ and
$(18, 7, 3, 3)$; these are $11^2 = (1,1,1,1,1)_3$, $20^2 = (1,1,1,1)_7$ and $7^3 = (1,1,1)_{18}$.

The ranges $x, y \ge 2$, $n \ge 3$, $q \ge 2$ are the standard ones for this equation (not
displayed in the paper).

Source: D. L. Kreher and D. R. Stinson, *On Minimum-Base Palindromic
Representations of Powers of 2*, INTEGERS 24 (2024), Article A69, Theorem 8
(`integers-2024-A69-thm-8`), quoting Bugeaud and Mihăilescu. -/
public theorem nagell_ljunggren_solutions (x y n q : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hn : 3 ≤ n) (hq : 2 ≤ q) (h : (x ^ n - 1) / (x - 1) = y ^ q)
    (hc : q = 2 ∨ 3 ∣ n ∨ 4 ∣ n ∨ (q = 3 ∧ n % 6 ≠ 5)) :
    (x, y, n, q) = (3, 11, 5, 2) ∨ (x, y, n, q) = (7, 20, 4, 2) ∨ (x, y, n, q) = (18, 7, 3, 3) := by
  have hS : S x n = y ^ q := by rw [S, Nat.geomSum_eq hx]; exact h
  rcases hc with rfl | h3 | h4 | ⟨rfl, h6⟩
  · rcases sq_solutions hx hn hS with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := three_dvd_solutions hx (by omega) h3 hq hS
    exact Or.inr (Or.inr rfl)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := four_dvd_solutions hx (by omega) h4 hq hS
    exact Or.inr (Or.inl rfl)
  · obtain ⟨rfl, rfl, rfl⟩ := cube_solutions hx hy hn h6 hS
    exact Or.inr (Or.inr rfl)

end MetaMathlibExt
