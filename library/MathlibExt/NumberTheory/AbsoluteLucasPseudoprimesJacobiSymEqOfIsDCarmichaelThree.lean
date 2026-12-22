/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import MathlibExt.Algebra.Polynomial.PrimeValueConditions
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimes
public import MathlibExt.NumberTheory.JacobiSymbolDiscriminant
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.ThreePrimeDCarmichael
public import MathlibExt.NumberTheory.ThreePrimeDCarmichaelDivisibility
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryCarmichaelOfPrimeKTuples
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesIsSignatureCarmichaelIff
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryFiveCarmichaelOfPrimeKTuples
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesPrimaryFiveCarmichaelPairsOfPrimeKTuples
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesPrimaryThirteenCarmichaelPairsOfPrimeKTuples
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Jacobi signs of three-prime absolute Lucas pseudoprimes

`MetaMathlibExt.jacobiSym_eq_of_isDCarmichael_three` shows that the Jacobi symbol of a
three-prime-factor $D$-Carmichael number is independent of its discriminant. The proof first
excludes repeated prime factors and then compares divisibility quotients at the three primes.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 13.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private lemma trace_congruent {D : ℤ} {n : ℕ}
    (hD : D % 4 = 0 ∨ D % 4 = 1) (ho : Odd n) (hc : IsCoprime D (n : ℤ))
    (A : ℤ) : ∃ P Q : ℤ, IsCoprime P Q ∧ P ^ 2 - 4 * Q = D ∧ P ≡ A [ZMOD n] := by
  have htwo : IsCoprime (2 : ℤ) n := Int.isCoprime_two_left.mpr (by exact_mod_cast ho)
  have hfour : IsCoprime (4 : ℤ) n := by
    convert htwo.mul_left htwo using 1
    norm_num
  obtain ⟨u, v, huv⟩ := hfour.mul_left hc
  have adjust (B : ℤ) : B + 4 * D * (u * (A - B)) ≡ A [ZMOD n] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨v * (A - B), ?_⟩
    linear_combination -(A - B) * huv
  let d := D / 4
  rcases hD with hD | hD
  · have hd : D = 4 * d := by dsimp [d]; omega
    let B := 2 * (1 + d)
    let w := 1 + d * (1 + 8 * (u * (A - B)))
    have hP : 2 * w = B + 4 * D * (u * (A - B)) := by rw [hd]; dsimp [w, B]; ring
    refine ⟨2 * w, w ^ 2 - d, IsCoprime.mul_left ?_ ?_, ?_, hP ▸ adjust B⟩
    · rw [Int.isCoprime_two_left, Int.odd_iff]
      dsimp [w]
      have hparity : d % 2 = 0 ∨ d % 2 = 1 := by omega
      rcases hparity with hd' | hd' <;>
        simp [Int.sub_emod, Int.add_emod, Int.mul_emod, pow_two, hd']
    · have hw : IsCoprime w d := by simp [w, isCoprime_one_left]
      simpa only [pow_two, IsCoprime.mul_sub_left_right_iff] using hw
    · rw [hd]
      ring
  · have hd : D = 4 * d + 1 := by dsimp [d]; omega
    let t := u * (A - 1)
    let P := 1 + 4 * D * t
    let Q := -d + 2 * D * t + 4 * D ^ 2 * t ^ 2
    have hdisc : P ^ 2 - 4 * Q = D := by dsimp [P, Q]; linear_combination -hd
    refine ⟨P, Q, ?_, hdisc, adjust 1⟩
    have hPD : IsCoprime P D := by
      dsimp [P]
      rw [show 4 * D * t = D * (4 * t) by ring]
      simp [isCoprime_one_left]
    obtain ⟨a, b, hab⟩ := hPD
    refine ⟨a + b * P, -4 * b, ?_⟩
    linear_combination hab + b * hdisc

-- Evaluate the Lucas recurrence in a ring where the square of the trace vanishes.
private lemma lucasU_cast_of_trace_sq_zero {R : Type*} [CommRing R]
    (s : LucasSequenceParams) (hP : (s.p : R) ^ 2 = 0) (k : ℕ) :
    (lucasU s (2 * k + 1) : R) = (-(s.q : R)) ^ k ∧
      (lucasU s (2 * k + 2) : R) = (s.p : R) * (k + 1 : ℕ) * (-(s.q : R)) ^ k := by
  induction k with
  | zero => simp [lucasU_add_two, lucasU_one, lucasU_zero]
  | succ k ih =>
    have hodd : (lucasU s (2 * (k + 1) + 1) : R) = (-(s.q : R)) ^ (k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, lucasU_add_two]
      push_cast
      rw [ih.1, show 2 * k + 1 + 1 = 2 * k + 2 by omega, ih.2, pow_succ]
      simp only [Nat.cast_add, Nat.cast_one]
      linear_combination ((k : R) + 1) * (-(s.q : R)) ^ k * hP
    refine ⟨hodd, ?_⟩
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, lucasU_add_two]
    push_cast
    rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega, hodd, ih.2, pow_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

private lemma squarefree_of_isDCarmichael {D : ℤ} {n : ℕ} (h : IsDCarmichael D n) :
    Squarefree n := by
  obtain ⟨hD, ho, hn, _, hc, hall⟩ := h
  have hn0 : n ≠ 0 := by omega
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hp₂
  have hpn : p ∣ n := (dvd_mul_right p p).trans hp₂
  let A := ∏ q ∈ n.primeFactors, q
  obtain ⟨P, Q, hPQ, hdisc, hPA⟩ := trace_congruent hD ho hc (A : ℤ)
  have hqP {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) : (q : ℤ) ∣ P := by
    apply (hPA.of_dvd (by exact_mod_cast hqn : (q : ℤ) ∣ n)).dvd_iff.mpr
    exact_mod_cast (Finset.dvd_prod_of_mem (fun q => q)
      (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩) : q ∣ A)
  have hQ : IsCoprime Q (n : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    apply Nat.Coprime.symm
    apply Nat.coprime_of_dvd
    intro q hq hqn hqQ
    have hqQi : (q : ℤ) ∣ Q := Int.natCast_dvd.mpr hqQ
    have hqD : (q : ℤ) ∣ D := hdisc ▸
      dvd_sub (dvd_pow (hqP hq hqn) (by decide : 2 ≠ 0)) (dvd_mul_of_dvd_right hqQi 4)
    have hu := hc.isUnit_of_dvd' hqD (by exact_mod_cast hqn : (q : ℤ) ∣ n)
    exact (Nat.prime_iff_prime_int.mp hq).not_isUnit hu
  have hQ0 : Q ≠ 0 := by
    intro he
    have hu := hQ.isUnit_of_dvd' (he ▸ dvd_zero (n : ℤ)) (dvd_rfl : (n : ℤ) ∣ n)
    simp [Int.isUnit_iff] at hu
    omega
  let s : LucasSequenceParams := ⟨P, Q, hQ0⟩
  have hpow : (p : ℤ) ^ 2 ∣ (n : ℤ) := by
    exact_mod_cast (by simpa [pow_two] using hp₂ : p ^ 2 ∣ n)
  have hP2 : ¬ (p : ℤ) ^ 2 ∣ P := by
    intro hd
    have hdA := (hPA.of_dvd hpow).dvd_iff.mp hd
    exact Nat.squarefree_iff_prime_squarefree.mp (Nat.squarefree_prod_primeFactors n) p hp
      (by exact_mod_cast (by simpa [pow_two] using hdA : (p : ℤ) * p ∣ (A : ℤ)))
  let e := jacobiSym D n
  have he : e = 1 ∨ e = -1 :=
    jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp hc)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (n : ℤ) - e = 2 * ((k : ℤ) + 1) := by
    obtain ⟨a, ha⟩ := ho
    refine ⟨if e = 1 then a - 1 else a, ?_⟩
    rcases he with he | he <;> simp [he] <;> omega
  have hkNat : ((n : ℤ) - e).toNat = 2 * k + 2 := by omega
  have hkC : IsCoprime ((k + 1 : ℕ) : ℤ) (p : ℤ) := by
    apply Nat.Coprime.isCoprime
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hd' : (p : ℤ) ∣ ((k + 1 : ℕ) : ℤ) := by exact_mod_cast hd
    have he' : (p : ℤ) ∣ e := by
      have hsub := dvd_sub (by exact_mod_cast hpn : (p : ℤ) ∣ n) (dvd_mul_of_dvd_right hd' 2)
      push_cast at hsub
      convert hsub using 1
      omega
    apply (Nat.prime_iff_prime_int.mp hp).not_dvd_one
    rcases he with he | he <;> simpa [he] using he'
  have hvanish := hpow.trans (hall s hPQ hdisc hQ)
  change (p : ℤ) ^ 2 ∣ lucasU s ((n : ℤ) - e).toNat at hvanish
  rw [hkNat] at hvanish
  have hZ : (lucasU s (2 * k + 2) : ZMod (p ^ 2)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (by push_cast; exact hvanish)
  have hpZ : (s.p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Int.cast_pow, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
    exact pow_dvd_pow_of_dvd (hqP hp hpn) _
  rw [(lucasU_cast_of_trace_sq_zero s hpZ k).2] at hZ
  have hd : (p : ℤ) ^ 2 ∣ P * ((k + 1 : ℕ) : ℤ) * (-Q) ^ k := by
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa only [s, Nat.cast_add, Nat.cast_one] using hZ
  have hcQ := hQ.of_isCoprime_of_dvd_right (by exact_mod_cast hpn : (p : ℤ) ∣ n)
  have hcancel : IsCoprime ((p : ℤ) ^ 2) (((k + 1 : ℕ) : ℤ) * (-Q) ^ k) :=
    (hkC.mul_left hcQ.neg_left.pow_left).symm.pow_left
  exact hP2 (hcancel.dvd_of_dvd_mul_right (by simpa only [mul_assoc] using hd))

private lemma prime_order_dvd {D : ℤ} {n p : ℕ} (h : IsDCarmichael D n) (hs : Squarefree n)
    (hp : p.Prime) (hpn : p ∣ n) :
    (p : ℤ) - jacobiSym D p ∣ (n : ℤ) - jacobiSym D n := by
  have hn := Nat.div_mul_cancel hpn
  have hc := Nat.coprime_of_squarefree_mul (hn.symm ▸ hs)
  have hd := threeQR_isDCarmichael_iff.cofactor_dvd hp hc (hn.symm ▸ h)
  have hm : n / p ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hn
    exact hs.ne_zero hn.symm
  have hj := jacobiSym.mul_right' D hm hp.ne_zero
  rw [hn] at hj
  have hn' : ((n / p : ℕ) : ℤ) * p = n := by exact_mod_cast hn
  rw [hj, ← hn']
  convert dvd_add (dvd_mul_left ((p : ℤ) - jacobiSym D p) ((n / p : ℕ) : ℤ))
    (dvd_mul_of_dvd_left hd (jacobiSym D p)) using 1
  ring

private lemma opposite_local_sign {p n a b : ℤ} (hp : 5 ≤ p)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (h₁ : p - a ∣ n - 1) (h₂ : p - b ∣ n + 1) :
    b = -a := by
  by_contra hne
  have he : b = a := by omega
  have hd : p - a ∣ 2 := by
    convert dvd_sub (he ▸ h₂) h₁ using 1
    ring
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hd
  omega

private lemma cofactor_of_signed_order {p m a b : ℤ} (ha : a = 1 ∨ a = -1)
    (hd : p - a ∣ p * m - a * b) :
    p - a ∣ m - b := by
  have h := dvd_sub hd (dvd_mul_left (p - a) m)
  have he : p * m - a * b - m * (p - a) = a * (m - b) := by ring
  rw [he] at h
  rcases ha with rfl | rfl
  · simpa only [one_mul] using h
  · simpa only [neg_one_mul, dvd_neg] using h

private lemma both_orders_dvd {p u : ℤ} (ho : Odd p) (h₁ : p - 1 ∣ u) (h₂ : p + 1 ∣ u) :
    p ^ 2 - 1 ∣ 2 * u := by
  obtain ⟨k, rfl⟩ := ho
  have hc : IsCoprime k (k + 1) := ⟨-1, 1, by ring⟩
  have htwo : 2 ∣ 2 * k + 1 - 1 := by simpa only [add_sub_cancel_right] using dvd_mul_right 2 k
  obtain ⟨w, hw⟩ := htwo.trans h₁
  rw [hw, show 2 * k + 1 - 1 = 2 * k by ring, mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)] at h₁
  rw [hw, show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
    mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)] at h₂
  obtain ⟨j, hj⟩ := hc.mul_dvd h₁ h₂
  refine ⟨j, ?_⟩
  rw [hw, hj]
  ring

private lemma signed_cofactor_orders {p m a b n : ℤ} (hp : 5 ≤ p) (ho : Odd p)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hn : n = p * m)
    (h₁ : p - a ∣ n - 1) (h₂ : p - b ∣ n + 1) :
    p ^ 2 - 1 ∣ 2 * (m - a) := by
  rw [opposite_local_sign hp ha hb h₁ h₂] at h₂
  have h := cofactor_of_signed_order (b := a) ha (by
    rw [← hn]
    rcases ha with rfl | rfl <;> simpa using h₁)
  have h' := cofactor_of_signed_order (b := a) (a := -a) (by omega) (by
    rw [← hn]
    rcases ha with rfl | rfl <;> simpa using h₂)
  rcases ha with rfl | rfl
  · exact both_orders_dvd ho h (by simpa using h')
  · exact both_orders_dvd ho (by simpa using h') (by simpa using h)

private lemma quotient_lt {a b u v x y : ℤ} (ha : 0 < a) (hab : a < b) (hu : 0 < u)
    (hvu : u < v) (hx : u = b * x) (hy : v = a * y) : x < y := by
  have hb : 0 < b := by omega
  have hxpos : 0 < x := pos_of_mul_pos_right (hx ▸ hu) hb.le
  by_contra! hn
  have hle := mul_le_mul_of_nonneg_left hn ha.le
  have hlt := mul_lt_mul_of_pos_right hab hxpos
  omega

-- The middle quotient is two. Comparing the product of the two square identities
-- with the smallest-prime quotient leaves an integer strictly between zero and eight.
private lemma middle_quotient_two {p q r c x : ℤ} (hp : 5 ≤ p) (hpq : p < q) (hqr : q < r)
    (hc : c = 1 ∨ c = -1) (hq : q ^ 2 = p * r + 2) (hr : r ^ 2 = 2 * p * q + 1 - 2 * c)
    (hx : 2 * (q * r + c) = (p ^ 2 - 1) * x) : False := by
  have hpr : p < r := by omega
  have hcBounds : -1 ≤ c ∧ c ≤ 1 := by omega
  have hX : 0 < q * r := mul_pos (by omega) (by omega)
  have hpq' : 0 < p * q := mul_pos (by omega) (by omega)
  have hpr' : 0 < p * r := mul_pos (by omega) (by omega)
  have hqp : p * q < q * r := by
    nlinarith [mul_pos (sub_pos.mpr hpr) (show 0 < q by omega)]
  have hrp : p * r < q * r := by
    nlinarith [mul_pos (sub_pos.mpr hpq) (show 0 < r by omega)]
  have hr2q : r < 2 * q := by
    by_contra! hl
    have := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ r + 2 * q by omega)
    nlinarith [mul_pos (sub_pos.mpr hpq) (show 0 < q by omega), sq_nonneg (q - 2)]
  have hid : (q * r) * (q * r - 2 * p ^ 2) =
      4 * p * q + (1 - 2 * c) * (p * r + 2) := by
    linear_combination r ^ 2 * hq + (p * r + 2) * hr
  have hpos : 0 < q * r - 2 * p ^ 2 := by
    have hright : 0 < 4 * p * q + (1 - 2 * c) * (p * r + 2) := by
      rcases hc with rfl | rfl <;>
        nlinarith [mul_pos (show 0 < 2 * q - r by omega) (show 0 < p by omega),
          mul_pos (show 0 < p - 1 by omega) (show 0 < q by omega)]
    exact pos_of_mul_pos_right (hid.symm ▸ hright) hX.le
  have hupper : q * r - 2 * p ^ 2 < 8 := by
    have hright : 4 * p * q + (1 - 2 * c) * (p * r + 2) < 8 * (q * r) := by
      rcases hc with rfl | rfl <;> nlinarith [mul_pos (show 0 < q - 1 by omega)
        (show 0 < r - 6 by omega)]
    have hprod : q * r * (q * r - 2 * p ^ 2) < q * r * 8 := by rw [hid]; linarith
    exact lt_of_mul_lt_mul_left hprod hX.le
  have hden : 0 < p ^ 2 - 1 := by nlinarith only [hp, sq_nonneg (p - 5)]
  have hx5 : 5 ≤ x := by
    by_contra! hl
    have hm := mul_le_mul_of_nonneg_left (show x ≤ 4 by omega) hden.le
    linarith only [hm, hx, hpos, hcBounds.1]
  have hm := mul_le_mul_of_nonneg_left hx5 hden.le
  nlinarith only [hm, hx, hupper, hcBounds.2, sq_nonneg (p - 5), hp]

private lemma no_opposite_quotients {p q r a b c : ℤ} (hp : 5 ≤ p)
    (hpq : p + 2 ≤ q) (hqr : q + 2 ≤ r) (hp' : Prime p) (hnd : ¬ p ∣ q)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (hs : a * b * c = 1)
    (hdp : p ^ 2 - 1 ∣ 2 * (q * r - a)) (hdq : q ^ 2 - 1 ∣ 2 * (p * r - b))
    (hdr : r ^ 2 - 1 ∣ 2 * (p * q - c)) : False := by
  obtain ⟨x, hx⟩ := hdp
  obtain ⟨y, hy⟩ := hdq
  obtain ⟨z, hz⟩ := hdr
  have haBounds : -1 ≤ a ∧ a ≤ 1 := by omega
  have hbBounds : -1 ≤ b ∧ b ≤ 1 := by omega
  have hcBounds : -1 ≤ c ∧ c ≤ 1 := by omega
  have h₁ : p ^ 2 - 1 < q ^ 2 - 1 := by
    nlinarith [mul_pos (show 0 < q - p by omega) (show 0 < q + p by omega)]
  have h₂ : q ^ 2 - 1 < r ^ 2 - 1 := by
    nlinarith [mul_pos (show 0 < r - q by omega) (show 0 < r + q by omega)]
  have h₃ : 0 < 2 * (p * q - c) := by
    nlinarith [mul_pos (show 0 < p - 1 by omega) (show 0 < q by omega)]
  have h₄ : 2 * (p * q - c) < 2 * (p * r - b) := by
    nlinarith [mul_nonneg (show 0 ≤ r - q - 2 by omega) (show 0 ≤ p by omega)]
  have h₅ : 2 * (p * r - b) < 2 * (q * r - a) := by
    nlinarith [mul_nonneg (show 0 ≤ q - p - 2 by omega) (show 0 ≤ r by omega)]
  have hxy := quotient_lt (by nlinarith [sq_nonneg (p - 5)]) h₁ (h₃.trans h₄) h₅ hy hx
  have hyz := quotient_lt (by nlinarith [sq_nonneg (q - 7)]) h₂ h₃ h₄ hz hy
  have hden : 0 < r ^ 2 - 1 := by nlinarith [sq_nonneg (r - 9)]
  have hzpos := pos_of_mul_pos_right (hz ▸ h₃) hden.le
  have hz1 : z = 1 := by
    by_contra hn
    have hm := mul_le_mul_of_nonneg_left (show 2 ≤ z by omega) hden.le
    nlinarith only [hm, hz, hcBounds.1,
      mul_pos (show 0 < r - p by omega) (show 0 < q by omega),
      mul_nonneg (show 0 ≤ r - q - 2 by omega) (show 0 ≤ r by omega), show 0 < r by omega]
  have hr : r ^ 2 = 2 * p * q + 1 - 2 * c := by rw [hz1, mul_one] at hz; linarith
  by_cases hy2 : y = 2
  · rw [hy2] at hy
    rcases hb with hb | hb
    · have he : p * r = q ^ 2 := by linarith
      apply hnd (hp'.dvd_of_dvd_pow (he ▸ dvd_mul_right p r))
    · have hac : a = -c := by
        rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num [hb] at hs <;> rfl
      rw [hac, sub_neg_eq_add] at hx
      exact middle_quotient_two hp (by omega) (by omega) hc (by linarith) hr hx
  · have hx4 : 4 ≤ x := by omega
    have hy3 : 3 ≤ y := by omega
    have hxBound := mul_le_mul_of_nonneg_left hx4
      (show 0 ≤ p ^ 2 - 1 by nlinarith only [hp, sq_nonneg (p - 5)])
    have hyBound := mul_le_mul_of_nonneg_left hy3
      (show 0 ≤ q ^ 2 - 1 by nlinarith only [hp, hpq, sq_nonneg (q - 7)])
    have hsum : 4 * p ^ 2 + 3 * q ^ 2 + r ^ 2 - 14 ≤ 2 * (p * q + p * r + q * r) := by
      linarith only [hxBound, hyBound, hx, hy, hr, haBounds.1, hbBounds.1, hcBounds.1]
    nlinarith only [hsum, hr, hcBounds.1, hp, sq_nonneg (p - q), sq_nonneg (q - r),
      sq_nonneg (r - p), sq_nonneg (p - 5)]

private lemma three_factors {n : ℕ} (hs : Squarefree n) (h3 : n.primeFactors.card = 3) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ n = p * q * r := by
  let f := n.primeFactors.orderEmbOfFin h3
  have hm (i : Fin 3) := Finset.orderEmbOfFin_mem n.primeFactors h3 i
  have hpq : f 0 < f 1 := f.strictMono (by decide)
  have hqr : f 1 < f 2 := f.strictMono (by decide)
  have hset : ({f 0, f 1, f 2} : Finset ℕ) = n.primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨hm 0, Finset.insert_subset_iff.mpr
        ⟨hm 1, Finset.singleton_subset_iff.mpr (hm 2)⟩⟩
    · simp [h3, hpq.ne, hqr.ne, (hpq.trans hqr).ne]
  refine ⟨f 0, f 1, f 2, Nat.prime_of_mem_primeFactors (hm 0),
    Nat.prime_of_mem_primeFactors (hm 1), Nat.prime_of_mem_primeFactors (hm 2), hpq, hqr, ?_⟩
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  rw [← hset] at hprod
  simpa [Finset.prod_insert, hpq.ne, hqr.ne, (hpq.trans hqr).ne, mul_assoc] using hprod.symm

private lemma no_opposite_signs {D D' : ℤ} {n : ℕ} (h3 : n.primeFactors.card = 3)
    (h : IsDCarmichael D n) (h' : IsDCarmichael D' n)
    (hpos : jacobiSym D n = 1) (hneg : jacobiSym D' n = -1) : False := by
  have hs := squarefree_of_isDCarmichael h
  obtain ⟨p, q, r, hp, hq, hr, hpq, hqr, rfl⟩ := three_factors hs h3
  have hpN : p ∣ p * q * r := (dvd_mul_right p q).trans (dvd_mul_right (p * q) r)
  have hqN : q ∣ p * q * r := (dvd_mul_left q p).trans (dvd_mul_right (p * q) r)
  have hrN : r ∣ p * q * r := dvd_mul_left r (p * q)
  have ho := h.2.1
  have odd_at {t : ℕ} (ht : t.Prime) (htN : t ∣ p * q * r) : Odd t :=
    ht.odd_of_ne_two (ho.ne_two_of_dvd_nat htN)
  have hop := odd_at hp hpN
  have hoq := odd_at hq hqN
  have hor := odd_at hr hrN
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨k, hk⟩ := hop; omega
  rcases eq_or_lt_of_le hp3 with rfl | hp3
  · obtain ⟨hthree, hq', hr'⟩ := (threeQR_isDCarmichael_iff hq hr hpq hqr).2 D D' h h'
    have he : jacobiSym D (3 * q * r) = jacobiSym D' (3 * q * r) := by
      rw [jacobiSym.mul_right' D (Nat.mul_ne_zero (by decide) hq.ne_zero) hr.ne_zero,
        jacobiSym.mul_right' D' (Nat.mul_ne_zero (by decide) hq.ne_zero) hr.ne_zero,
        jacobiSym.mul_right' D (by decide) hq.ne_zero,
        jacobiSym.mul_right' D' (by decide) hq.ne_zero, hthree, hq', hr']
    rw [hpos, hneg] at he
    omega
  have hp5 : 5 ≤ (p : ℤ) := by obtain ⟨k, hk⟩ := hop; omega
  have hpq2 : (p : ℤ) + 2 ≤ q := by obtain ⟨i, hi⟩ := hop; obtain ⟨j, hj⟩ := hoq; omega
  have hqr2 : (q : ℤ) + 2 ≤ r := by obtain ⟨i, hi⟩ := hoq; obtain ⟨j, hj⟩ := hor; omega
  have signs {E : ℤ} (hE : IsDCarmichael E (p * q * r)) {t : ℕ} (ht : t ∣ p * q * r) :=
    jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp
      (hE.2.2.2.2.1.of_isCoprime_of_dvd_right (by exact_mod_cast ht : (t : ℤ) ∣ ↑(p * q * r))))
  have orders {t : ℕ} (ht : t.Prime) (htN : t ∣ p * q * r) :
      ((t : ℤ) - jacobiSym D t ∣ (↑(p * q * r) : ℤ) - 1) ∧
      ((t : ℤ) - jacobiSym D' t ∣ (↑(p * q * r) : ℤ) + 1) := by
    constructor
    · simpa [hpos] using prime_order_dvd h hs ht htN
    · simpa [hneg] using prime_order_dvd h' hs ht htN
  have cofactors {t : ℕ} {m : ℤ} (ht : t.Prime) (htN : t ∣ p * q * r) (ht5 : 5 ≤ (t : ℤ))
      (hm : (↑(p * q * r) : ℤ) = t * m) :
      (t : ℤ) ^ 2 - 1 ∣ 2 * (m - jacobiSym D t) :=
    signed_cofactor_orders ht5 (by exact_mod_cast odd_at ht htN) (signs h htN)
      (signs h' htN) hm (orders ht htN).1 (orders ht htN).2
  have hprod := hpos
  rw [jacobiSym.mul_right' D (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
    jacobiSym.mul_right' D hp.ne_zero hq.ne_zero] at hprod
  have hnd : ¬ (p : ℤ) ∣ (q : ℤ) := by
    exact_mod_cast (hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq).mpr hpq.ne))
  exact no_opposite_quotients hp5 hpq2 hqr2 (Nat.prime_iff_prime_int.mp hp)
    hnd (signs h hpN) (signs h hqN) (signs h hrN) hprod
    (cofactors hp hpN hp5 (by push_cast; ring)) (cofactors hq hqN (by omega) (by push_cast; ring))
    (cofactors hr hrN (by omega) (by push_cast; ring))

end Helpers

/-- **Three-prime-factor $D$-Carmichael numbers have a single Jacobi sign.** Let $D$ and $D'$ be
integers and let $n$ be a natural number with exactly three distinct prime factors. If $n$ is both
$D$-Carmichael and $D'$-Carmichael, then the Jacobi symbols agree:
$\left(\frac{D}{n}\right) = \left(\frac{D'}{n}\right)$.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 13 (`integers-2026-A102-thm-13`). -/
public theorem jacobiSym_eq_of_isDCarmichael_three {D D' : ℤ} {n : ℕ}
    (h3 : n.primeFactors.card = 3) (h : IsDCarmichael D n) (h' : IsDCarmichael D' n) :
    jacobiSym D n = jacobiSym D' n
    := by
  have hs := jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp h.2.2.2.2.1)
  have hs' := jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp h'.2.2.2.2.1)
  rcases hs with hp | hn <;> rcases hs' with hp' | hn'
  · exact hp.trans hp'.symm
  · exact (no_opposite_signs h3 h h' hp hn').elim
  · exact (no_opposite_signs h3 h' h hp' hn).elim
  · exact hn.trans hn'.symm

end

end MetaMathlibExt
