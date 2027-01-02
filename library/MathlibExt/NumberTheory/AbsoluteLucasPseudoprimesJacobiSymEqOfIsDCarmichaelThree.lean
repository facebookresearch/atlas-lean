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
import MathlibExt.NumberTheory.TwoPrimeDCarmichael
import Mathlib.Data.Finset.Sort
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
  have hs := h.squarefree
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
  have orders {t : ℕ} (ht : t.Prime) (htN : t ∣ p * q * r) :
      ((t : ℤ) - jacobiSym D t ∣ (↑(p * q * r) : ℤ) - 1) ∧
      ((t : ℤ) - jacobiSym D' t ∣ (↑(p * q * r) : ℤ) + 1) := by
    have hmem := Nat.mem_primeFactors.mpr ⟨ht, htN, hs.ne_zero⟩
    constructor
    · simpa [hpos] using h.local_divisibility hmem
    · simpa [hneg] using h'.local_divisibility hmem
  have cofactors {t : ℕ} {m : ℤ} (ht : t.Prime) (htN : t ∣ p * q * r) (ht5 : 5 ≤ (t : ℤ))
      (hm : (↑(p * q * r) : ℤ) = t * m) :
      (t : ℤ) ^ 2 - 1 ∣ 2 * (m - jacobiSym D t) :=
    signed_cofactor_orders ht5 (by exact_mod_cast odd_at ht htN) (h.sign_of_dvd htN)
      (h'.sign_of_dvd htN) hm (orders ht htN).1 (orders ht htN).2
  have hprod := hpos
  rw [jacobiSym.mul_right' D (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
    jacobiSym.mul_right' D hp.ne_zero hq.ne_zero] at hprod
  have hnd : ¬ (p : ℤ) ∣ (q : ℤ) := by
    exact_mod_cast (hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq).mpr hpq.ne))
  exact no_opposite_quotients hp5 hpq2 hqr2 (Nat.prime_iff_prime_int.mp hp)
    hnd (h.sign_of_dvd hpN) (h.sign_of_dvd hqN) (h.sign_of_dvd hrN) hprod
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
  have hs := h.sign_of_dvd dvd_rfl
  have hs' := h'.sign_of_dvd dvd_rfl
  rcases hs with hp | hn <;> rcases hs' with hp' | hn'
  · exact hp.trans hp'.symm
  · exact (no_opposite_signs h3 h h' hp hn').elim
  · exact (no_opposite_signs h3 h' h hp' hn).elim
  · exact hn.trans hn'.symm

end

end MetaMathlibExt
