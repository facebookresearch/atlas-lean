/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import MathlibExt.Algebra.Polynomial.KasselReutenauerLaurentCoefficients
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# $C_n(q)/q^n$ as a sum over the solutions of $h(h + 1 + 2a) = 2n$

For every `n`, the Laurent polynomial `C_n(q)/q^n = (q - 2 + q⁻¹) P̄_n(q + q⁻¹)` equals the sum
of `(-1)^h (q^a + q^{-a})` over the pairs `(h, a)` with `1 ≤ h ≤ 2n`, `-n ≤ a ≤ n` and
`h (h + 1 + 2a) = 2n`, and two solutions with the same `|a|` coincide. Each odd divisor `d`
of `n` contributes the two solutions `(d, r_n(d))` and `(2(n/d), -r_n(d) - 1)` where
`r_n(d) = n/d - (d+1)/2`, of odd and even length respectively. The source states both
claims for `n ≥ 1`; at `n = 0` they still hold (the sum side trivially, since `P̄₀ = 0` and the
range of `h` is empty).

Statements from C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer
Sequences*, Journal of Integer Sequences 29 (2026), Article 26.4.4
(arXiv:2507.15780).
-/

open Polynomial

namespace MetaMathlibExt

-- The summand `(-1)^h (q^a + q^{-a})` of the solution sum.
private noncomputable def solSummand (p : ℕ × ℤ) : LaurentPolynomial ℤ :=
  (-1) ^ p.1 * (LaurentPolynomial.T p.2 + LaurentPolynomial.T (-p.2))

-- The pairs in the `1 ≤ h ≤ 2n`, `-n ≤ a ≤ n` range satisfying `h (h + 1 + 2a) = 2n`.
private def solSet (n : ℕ) : Finset (ℕ × ℤ) :=
  (Finset.Icc 1 (2 * n) ×ˢ Finset.Icc (-(n : ℤ)) n).filter
    (fun p : ℕ × ℤ => (p.1 : ℤ) * (p.1 + 1 + 2 * p.2) = 2 * n)

private def oddDivisors (n : ℕ) : Finset ℕ := (Nat.divisors n).filter Odd

-- `r_n(d) = n/d - (d+1)/2` as in the odd-divisor formula.
private def radInt (n d : ℕ) : ℤ := ((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)

-- The solution length from an odd divisor: `d` or `2 * (n/d)` by parity choice.
private def lenOf (n : ℕ) : ℕ × Bool → ℕ
  | (d, false) => d
  | (d, true) => 2 * (n / d)

-- The solution offset from an odd divisor: `r_n(d)` or `-r_n(d) - 1` by parity choice.
private def offOf (n : ℕ) : ℕ × Bool → ℤ
  | (d, false) => radInt n d
  | (d, true) => -radInt n d - 1

private def emb (n : ℕ) (p : ℕ × Bool) : ℕ × ℤ := (lenOf n p, offOf n p)

-- For odd `d`, `(d+1)/2` is an exact half of `d + 1`.
private theorem odd_two_mul_half_add_one {d : ℕ} (ho : Odd d) :
    2 * ((((d + 1) / 2 : ℕ)) : ℤ) = (d : ℤ) + 1 := by
  obtain ⟨j, hj⟩ := ho
  omega

-- Each odd divisor with either parity choice satisfies the solution equation.
private theorem emb_product {n : ℕ} {p : ℕ × Bool} (hp : p.1 ∈ oddDivisors n) :
    0 < lenOf n p ∧ ((lenOf n p : ℕ) : ℤ) * ((lenOf n p : ℕ) + 1 + 2 * offOf n p) =
      2 * (n : ℤ) := by
  obtain ⟨d, b⟩ := p
  obtain ⟨hdvd, ho⟩ := Finset.mem_filter.mp hp
  have hdvd' := Nat.dvd_of_mem_divisors hdvd
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hdvd
  have hprod : d * (n / d) = n := Nat.mul_div_cancel' hdvd'
  have hhalf := odd_two_mul_half_add_one ho
  cases b
  · refine ⟨?_, ?_⟩
    · simpa [lenOf] using hdpos
    · simp only [lenOf, offOf]
      have hinner : (d : ℤ) + 1 + 2 * radInt n d = 2 * ((n / d : ℕ) : ℤ) := by
        simp only [radInt]
        omega
      rw [hinner]
      exact_mod_cast (show d * (2 * (n / d)) = 2 * n by linear_combination 2 * hprod)
  · refine ⟨?_, ?_⟩
    · simp only [lenOf]
      have hn0 : 0 < n := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hdvd).2
      have hdn : d ≤ n := Nat.le_of_dvd hn0 hdvd'
      have hm : 0 < n / d := Nat.div_pos hdn hdpos
      omega
    · simp only [lenOf, offOf]
      have hinner : ((2 * (n / d) : ℕ) : ℤ) + 1 + 2 * (-radInt n d - 1) = (d : ℤ) := by
        simp only [radInt]
        omega
      rw [hinner]
      exact_mod_cast (show 2 * (n / d) * d = 2 * n by linear_combination 2 * hprod)

-- The lengths and offsets from odd divisors lie in the solution range.
private theorem emb_mem_ranges {n : ℕ} {p : ℕ × Bool}
    (hp : p.1 ∈ oddDivisors n) :
    1 ≤ lenOf n p ∧ lenOf n p ≤ 2 * n ∧ -(n : ℤ) ≤ offOf n p ∧ offOf n p ≤ (n : ℤ) := by
  obtain ⟨d, b⟩ := p
  obtain ⟨hdvd, -⟩ := Finset.mem_filter.mp hp
  have hdvd' := Nat.dvd_of_mem_divisors hdvd
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hdvd
  have hn0 : 0 < n := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hdvd).2
  have hdn : d ≤ n := Nat.le_of_dvd hn0 hdvd'
  have hqn : n / d ≤ n := Nat.div_le_self n d
  have hXnonneg : (0 : ℤ) ≤ ((n / d : ℕ) : ℤ) := Nat.cast_nonneg _
  have hXle : ((n / d : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hqn
  cases b
  · simp only [lenOf, offOf]
    refine ⟨hdpos, by omega, ?_, ?_⟩
    · simp only [radInt]
      omega
    · simp only [radInt]
      omega
  · simp only [lenOf, offOf]
    have hm : 0 < n / d := Nat.div_pos hdn hdpos
    refine ⟨by omega, by omega, ?_, ?_⟩
    · simp only [radInt]
      omega
    · simp only [radInt]
      omega

-- Odd divisors with either parity choice land in the solution set.
private theorem emb_mem_solSet {n : ℕ} {p : ℕ × Bool}
    (hp : p ∈ oddDivisors n ×ˢ (Finset.univ : Finset Bool)) : emb n p ∈ solSet n := by
  have hp1 : p.1 ∈ oddDivisors n := (Finset.mem_product.mp hp).1
  have hmem := emb_mem_ranges hp1
  have hprod := (emb_product hp1).2
  simp only [solSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨⟨hmem.1, hmem.2.1⟩, hmem.2.2.1, hmem.2.2.2⟩, hprod⟩

-- Distinct odd divisors or parity choices give distinct solutions.
private theorem emb_injective {n : ℕ} {p q : ℕ × Bool}
    (hp : p.1 ∈ oddDivisors n) (hq : q.1 ∈ oddDivisors n) (heq : emb n p = emb n q) :
    p = q := by
  obtain ⟨d, b⟩ := p
  obtain ⟨e, c⟩ := q
  have hp' : d ∈ oddDivisors n := hp
  have hq' : e ∈ oddDivisors n := hq
  have hlen : lenOf n (d, b) = lenOf n (e, c) := congrArg Prod.fst heq
  obtain ⟨hdvd, ho⟩ := Finset.mem_filter.mp hp'
  obtain ⟨hdvd', ho'⟩ := Finset.mem_filter.mp hq'
  have hdvd'' := Nat.dvd_of_mem_divisors hdvd
  have hdvd''' := Nat.dvd_of_mem_divisors hdvd'
  have hn0 : 0 < n := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hdvd).2
  cases b <;> cases c <;> simp only [lenOf] at hlen
  · exact Prod.ext hlen rfl
  · rw [Nat.odd_iff] at ho
    omega
  · rw [Nat.odd_iff] at ho'
    omega
  · have hdiv : n / d = n / e := by omega
    have hde : d = e := (Nat.div_eq_iff_eq_of_dvd_dvd (by omega) hdvd'' hdvd''').mp hdiv
    exact Prod.ext hde rfl

-- Every solution comes from an odd divisor with a parity choice.
private theorem emb_surjective {n : ℕ} {q : ℕ × ℤ} (hq : q ∈ solSet n) :
    ∃ p, ∃ (_ : p ∈ oddDivisors n ×ˢ (Finset.univ : Finset Bool)), emb n p = q := by
  obtain ⟨h, a⟩ := q
  simp only [solSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
  obtain ⟨⟨⟨hh1, hh2⟩, ⟨ha1, ha2⟩⟩, hprod⟩ := hq
  have hn : 1 ≤ n := by omega
  have hpos : (0 : ℤ) < (h : ℤ) := by exact_mod_cast hh1
  have h2npos : (0 : ℤ) < 2 * (n : ℤ) := by
    have h2n : 0 < 2 * n := by omega
    exact_mod_cast h2n
  have hSpos : (0 : ℤ) < (h : ℤ) + 1 + 2 * a := by
    have hmul : (0 : ℤ) < (h : ℤ) * ((h : ℤ) + 1 + 2 * a) := by rw [hprod]; exact h2npos
    exact pos_of_mul_pos_right hmul hpos.le
  rcases Nat.even_or_odd h with hev | hod
  · -- The cofactor is odd, giving the even-length solution.
    obtain ⟨j, hj⟩ := hev
    set t : ℕ := (((h : ℤ) + 1 + 2 * a).toNat) with ht
    have hSmod : ((h : ℤ) + 1 + 2 * a) % 2 = 1 := by omega
    have hSodd : Odd ((h : ℤ) + 1 + 2 * a) := Int.odd_iff.mpr hSmod
    have hSt : ((t : ℕ) : ℤ) = (h : ℤ) + 1 + 2 * a := by
      rw [ht]
      exact Int.toNat_of_nonneg hSpos.le
    have hodd : Odd t := by
      rw [ht, Nat.odd_iff]
      omega
    have hcop : Nat.Coprime t 2 := Nat.coprime_two_right.mpr hodd
    have hdvd2n : t ∣ 2 * n := by
      have hdvdZ : (((t : ℕ)) : ℤ) ∣ 2 * (n : ℤ) := by
        rw [hSt]
        refine ⟨(h : ℤ), ?_⟩
        rw [mul_comm ((h : ℤ) + 1 + 2 * a) (h : ℤ)]
        exact hprod.symm
      exact_mod_cast hdvdZ
    have hdvdn : t ∣ n := by
      have hdvd' : t ∣ n * 2 := by rwa [mul_comm]
      exact hcop.dvd_of_dvd_mul_right hdvd'
    have hmem : t ∈ oddDivisors n :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvdn, by omega⟩, hodd⟩
    refine ⟨(t, true), Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩, ?_⟩
    have hprod' : t * (n / t) = n := Nat.mul_div_cancel' hdvdn
    have hStpos : 0 < t := by omega
    have hH2 : (h : ℤ) = 2 * ((n / t : ℕ) : ℤ) := by
      have h2 : (2 * ((n / t : ℕ) : ℤ)) * (((t : ℕ)) : ℤ) = 2 * (n : ℤ) := by
        exact_mod_cast (show 2 * (n / t) * t = 2 * n by linear_combination 2 * hprod')
      have hne : (((t : ℕ)) : ℤ) ≠ 0 := by exact_mod_cast hStpos.ne'
      rw [← hSt] at hprod
      apply mul_right_cancel₀ hne
      linear_combination hprod - h2
    have hhalf : 2 * ((((t + 1) / 2 : ℕ)) : ℤ) = (((t : ℕ)) : ℤ) + 1 :=
      odd_two_mul_half_add_one hodd
    have hoff : offOf n (t, true) = a := by
      simp only [offOf, radInt]
      omega
    have hlen : lenOf n (t, true) = h := by
      simp only [lenOf]
      exact_mod_cast hH2.symm
    exact Prod.ext hlen hoff
  · -- An odd length is itself the odd divisor.
    have hcop : Nat.Coprime h 2 := Nat.coprime_two_right.mpr hod
    have hdvd2n : h ∣ 2 * n := by
      have hdvdZ : ((h : ℤ)) ∣ 2 * (n : ℤ) := ⟨(h : ℤ) + 1 + 2 * a, hprod.symm⟩
      exact_mod_cast hdvdZ
    have hdvdn : h ∣ n := by
      have hdvd' : h ∣ n * 2 := by rwa [mul_comm]
      exact hcop.dvd_of_dvd_mul_right hdvd'
    have hmem : h ∈ oddDivisors n :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvdn, by omega⟩, hod⟩
    refine ⟨(h, false), Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩, ?_⟩
    have hprod' : h * (n / h) = n := Nat.mul_div_cancel' hdvdn
    have hS2 : (h : ℤ) + 1 + 2 * a = 2 * ((n / h : ℕ) : ℤ) := by
      have h2 : (h : ℤ) * (2 * ((n / h : ℕ) : ℤ)) = 2 * (n : ℤ) := by
        exact_mod_cast (show h * (2 * (n / h)) = 2 * n by linear_combination 2 * hprod')
      have h0 : (h : ℤ) * (((h : ℤ) + 1 + 2 * a) - 2 * ((n / h : ℕ) : ℤ)) = 0 := by
        linear_combination hprod - h2
      have hsub : ((h : ℤ) + 1 + 2 * a) - 2 * ((n / h : ℕ) : ℤ) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (ne_of_gt hpos)
      omega
    have hhalf : 2 * ((((h + 1) / 2 : ℕ)) : ℤ) = (h : ℤ) + 1 :=
      odd_two_mul_half_add_one hod
    have hoff : offOf n (h, false) = a := by
      simp only [offOf, radInt]
      omega
    have hlen : lenOf n (h, false) = h := rfl
    exact Prod.ext hlen hoff

-- Two solutions with the same `|a|` coincide.
private theorem uniq_of_abs_eq {n h h' : ℕ} {a a' : ℤ} (hh : 1 ≤ h)
    (hh' : 1 ≤ h') (e : (h : ℤ) * (h + 1 + 2 * a) = 2 * n)
    (e' : (h' : ℤ) * (h' + 1 + 2 * a') = 2 * n) (hab : |a| = |a'|) : h = h' ∧ a = a' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hp : (0 : ℤ) < (h : ℤ) := by exact_mod_cast hh
    have hp' : (0 : ℤ) < (h' : ℤ) := by exact_mod_cast hh'
    have e0 : (h : ℤ) * (h + 1 + 2 * a) = 0 := by simpa using e
    have e0' : (h' : ℤ) * (h' + 1 + 2 * a') = 0 := by simpa using e'
    have f := (mul_eq_zero.mp e0).resolve_left hp.ne'
    have f' := (mul_eq_zero.mp e0').resolve_left hp'.ne'
    have ha : a < 0 := by omega
    have ha' : a' < 0 := by omega
    rw [abs_of_neg ha, abs_of_neg ha'] at hab
    constructor <;> omega
  have hpos : (0 : ℤ) < (h : ℤ) := by exact_mod_cast hh
  have hpos' : (0 : ℤ) < (h' : ℤ) := by exact_mod_cast hh'
  have h2npos : (0 : ℤ) < 2 * (n : ℤ) := by
    have h2n : 0 < 2 * n := by omega
    exact_mod_cast h2n
  have hfpos : (0 : ℤ) < (h : ℤ) + 1 + 2 * a := by
    have hmul : (0 : ℤ) < (h : ℤ) * ((h : ℤ) + 1 + 2 * a) := by rw [e]; exact h2npos
    exact pos_of_mul_pos_right hmul hpos.le
  have hfpos' : (0 : ℤ) < (h' : ℤ) + 1 + 2 * a' := by
    have hmul : (0 : ℤ) < (h' : ℤ) * ((h' : ℤ) + 1 + 2 * a') := by rw [e']; exact h2npos
    exact pos_of_mul_pos_right hmul hpos'.le
  by_cases heq : a = a'
  · subst heq
    have hz : ((h : ℤ) - h') * ((h : ℤ) + h' + 1 + 2 * a) = 0 := by
      linear_combination e - e'
    have hne : ((h : ℤ) + h' + 1 + 2 * a) ≠ 0 := ne_of_gt (by omega)
    have hsub : (h : ℤ) - h' = 0 := (mul_eq_zero.mp hz).resolve_right hne
    have hcast : (h : ℤ) = (h' : ℤ) := by omega
    exact ⟨by exact_mod_cast hcast, rfl⟩
  · have hneg : a = -a' := (abs_eq_abs.mp hab).resolve_left heq
    rcases lt_or_gt_of_ne heq with hlt | hgt
    · exfalso
      have h3 : (0 : ℤ) < a' := by omega
      have heq2 : (h' : ℤ) * ((h' : ℤ) + 1 + 2 * a') =
          ((h : ℤ) + 1 + 2 * a) * (((h : ℤ) + 1 + 2 * a) + 2 * a' - 1) := by
        have hf : (h : ℤ) + 1 + 2 * a + 2 * a' - 1 = (h : ℤ) := by omega
        rw [hf, mul_comm ((h : ℤ) + 1 + 2 * a) (h : ℤ), e, e']
      -- For opposite nonzero starting offsets, the two products cannot agree.
      have hz : ((h' : ℤ) - ((h : ℤ) + 1 + 2 * a) + 1) *
          ((h' : ℤ) + ((h : ℤ) + 1 + 2 * a)) +
          (2 * a') * ((h' : ℤ) - ((h : ℤ) + 1 + 2 * a)) = 0 := by
        linear_combination heq2
      by_cases hle : (h : ℤ) + 1 + 2 * a ≤ (h' : ℤ)
      · have hp := mul_pos
          (show 0 < (h' : ℤ) - ((h : ℤ) + 1 + 2 * a) + 1 by omega)
          (show 0 < (h' : ℤ) + ((h : ℤ) + 1 + 2 * a) by omega)
        have hq := mul_nonneg (show 0 ≤ 2 * a' by omega) (sub_nonneg.mpr hle)
        omega
      · have hp := mul_nonpos_of_nonpos_of_nonneg
          (show (h' : ℤ) - ((h : ℤ) + 1 + 2 * a) + 1 ≤ 0 by omega)
          (show 0 ≤ (h' : ℤ) + ((h : ℤ) + 1 + 2 * a) by omega)
        have hq := mul_neg_of_pos_of_neg (show 0 < 2 * a' by omega)
          (show (h' : ℤ) - ((h : ℤ) + 1 + 2 * a) < 0 by omega)
        omega
    · exfalso
      have h3 : (0 : ℤ) < a := by omega
      have heq2 : (h : ℤ) * ((h : ℤ) + 1 + 2 * a) =
          ((h' : ℤ) + 1 + 2 * a') * (((h' : ℤ) + 1 + 2 * a') + 2 * a - 1) := by
        have hf : (h' : ℤ) + 1 + 2 * a' + 2 * a - 1 = (h' : ℤ) := by omega
        rw [hf, mul_comm ((h' : ℤ) + 1 + 2 * a') (h' : ℤ), e', e]
      -- For opposite nonzero starting offsets, the two products cannot agree.
      have hz : ((h : ℤ) - ((h' : ℤ) + 1 + 2 * a') + 1) *
          ((h : ℤ) + ((h' : ℤ) + 1 + 2 * a')) +
          (2 * a) * ((h : ℤ) - ((h' : ℤ) + 1 + 2 * a')) = 0 := by
        linear_combination heq2
      by_cases hle : (h' : ℤ) + 1 + 2 * a' ≤ (h : ℤ)
      · have hp := mul_pos
          (show 0 < (h : ℤ) - ((h' : ℤ) + 1 + 2 * a') + 1 by omega)
          (show 0 < (h : ℤ) + ((h' : ℤ) + 1 + 2 * a') by omega)
        have hq := mul_nonneg (show 0 ≤ 2 * a by omega) (sub_nonneg.mpr hle)
        omega
      · have hp := mul_nonpos_of_nonpos_of_nonneg
          (show (h : ℤ) - ((h' : ℤ) + 1 + 2 * a') + 1 ≤ 0 by omega)
          (show 0 ≤ (h : ℤ) + ((h' : ℤ) + 1 + 2 * a') by omega)
        have hq := mul_neg_of_pos_of_neg (show 0 < 2 * a by omega)
          (show (h : ℤ) - ((h' : ℤ) + 1 + 2 * a') < 0 by omega)
        omega

-- The monomial pair `q^a + q^{-a}`.
private noncomputable def pairLP (a : ℤ) : LaurentPolynomial ℤ :=
  LaurentPolynomial.T a + LaurentPolynomial.T (-a)

private theorem pairLP_neg (r : ℤ) : pairLP (-r) = pairLP r := by
  simp only [pairLP, neg_neg]
  rw [add_comm]

private theorem pairLP_add_one (r : ℤ) : pairLP (r + 1) = pairLP (-r - 1) := by
  have h1 : (-(r + 1)) = -r - 1 := by ring
  have h2 : (-(-r - 1)) = r + 1 := by ring
  simp only [pairLP, h1, h2]
  rw [add_comm]

private theorem laurent_factor_eq :
    (LaurentPolynomial.T (-1) * (LaurentPolynomial.T 1 - 1) ^ 2 : LaurentPolynomial ℤ) =
      LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1) := by
  have hinv : (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) = 1 := by
    rw [← LaurentPolynomial.T_add]
    exact LaurentPolynomial.T_zero
  linear_combination (LaurentPolynomial.T 1 - 2) * hinv

-- The factor times a partial sum is a difference of monomial pairs.
private theorem laurent_of_partial (k : ℕ) :
    (LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) *
        aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
          (chebyshevCPartialSum k) =
      pairLP ((k : ℤ) + 1) - pairLP (k : ℤ) := by
  have h := chebyshevCPartialSum_laurent_identity k
  have hneg : (-((k : ℤ) + 1)) = -(k : ℤ) - 1 := by ring
  rw [← laurent_factor_eq, ← h]
  simp only [pairLP, hneg]
  ring

-- `C_n(q)/q^n` as a sum of monomial-pair differences over the odd divisors.
private theorem lhs_eq_oddDivisor_sum (n : ℕ) :
    (LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) *
        aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
          (kasselReutenauerPoly n) =
      ∑ d ∈ oddDivisors n, (pairLP (-radInt n d - 1) - pairLP (radInt n d)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : kasselReutenauerPoly 0 = 0 := by
      simp [kasselReutenauerPoly, kasselReutenauerCoeff]
    simp [h0, oddDivisors]
  have hodd := kasselReutenauerPoly_eq_oddDivisor_sum n hn
  have hodd' : kasselReutenauerPoly n =
      ∑ d ∈ (Nat.divisors n).filter (fun d => Odd d ∧ 0 ≤ radInt n d),
          chebyshevCPartialSum (radInt n d).toNat -
        ∑ d ∈ (Nat.divisors n).filter (fun d => Odd d ∧ radInt n d < 0),
          chebyshevCPartialSum (-radInt n d - 1).toNat := hodd
  have hA : ∀ d ∈ (Nat.divisors n).filter (fun d => Odd d ∧ 0 ≤ radInt n d),
      (LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) *
          aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
            (chebyshevCPartialSum (radInt n d).toNat) =
        pairLP (-radInt n d - 1) - pairLP (radInt n d) := by
    intro d hd
    have hr : 0 ≤ radInt n d := (Finset.mem_filter.mp hd).2.2
    have hto : (((radInt n d).toNat : ℕ) : ℤ) = radInt n d := Int.toNat_of_nonneg hr
    rw [laurent_of_partial, hto, pairLP_add_one]
  have hB : ∀ d ∈ (Nat.divisors n).filter (fun d => Odd d ∧ radInt n d < 0),
      (LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) *
          aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
            (chebyshevCPartialSum (-radInt n d - 1).toNat) =
        pairLP (radInt n d) - pairLP (-radInt n d - 1) := by
    intro d hd
    have hr : radInt n d < 0 := (Finset.mem_filter.mp hd).2.2
    have hs : 0 ≤ -radInt n d - 1 := by omega
    have hto : (((-radInt n d - 1).toNat : ℕ) : ℤ) = -radInt n d - 1 :=
      Int.toNat_of_nonneg hs
    rw [laurent_of_partial, hto]
    have h1 : -radInt n d - 1 + 1 = -(radInt n d) := by ring
    rw [h1, pairLP_neg]
  have eA : (∑ d ∈ (Nat.divisors n).filter (fun d => Odd d ∧ 0 ≤ radInt n d),
        (LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) *
          aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
            (chebyshevCPartialSum (radInt n d).toNat)) =
      ∑ d ∈ (Nat.divisors n).filter (fun d => Odd d ∧ 0 ≤ radInt n d),
        (pairLP (-radInt n d - 1) - pairLP (radInt n d)) := Finset.sum_congr rfl hA
  have eB : (∑ d ∈ (Nat.divisors n).filter (fun d => Odd d ∧ radInt n d < 0),
        (LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) *
          aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
            (chebyshevCPartialSum (-radInt n d - 1).toNat)) =
      ∑ d ∈ (Nat.divisors n).filter (fun d => Odd d ∧ radInt n d < 0),
        (pairLP (radInt n d) - pairLP (-radInt n d - 1)) := Finset.sum_congr rfl hB
  have eAset : (Nat.divisors n).filter (fun d => Odd d ∧ 0 ≤ radInt n d) =
      (oddDivisors n).filter (fun d => 0 ≤ radInt n d) := by
    rw [oddDivisors, Finset.filter_filter]
  have eBset : (Nat.divisors n).filter (fun d => Odd d ∧ radInt n d < 0) =
      (oddDivisors n).filter (fun d => radInt n d < 0) := by
    rw [oddDivisors, Finset.filter_filter]
  have eBneg : (∑ d ∈ (oddDivisors n).filter (fun d => radInt n d < 0),
        (pairLP (radInt n d) - pairLP (-radInt n d - 1))) =
      -(∑ d ∈ (oddDivisors n).filter (fun d => radInt n d < 0),
        (pairLP (-radInt n d - 1) - pairLP (radInt n d))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hBset : (oddDivisors n).filter (fun d => radInt n d < 0) =
      (oddDivisors n).filter (fun d => ¬ 0 ≤ radInt n d) := by
    ext d
    simp only [Finset.mem_filter, not_le]
  simp only [hodd', map_sub, mul_sub, map_sum, Finset.mul_sum]
  rw [eA, eB, eAset, eBset, eBneg, hBset, sub_neg_eq_add]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

-- Each odd divisor contributes its two signed solution summands.
private theorem oddDivisor_sum_eq_index_sum (n : ℕ) :
    (∑ d ∈ oddDivisors n, (pairLP (-radInt n d - 1) - pairLP (radInt n d))) =
      ∑ p ∈ oddDivisors n ×ˢ (Finset.univ : Finset Bool), solSummand (emb n p) := by
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨-, ho⟩ := Finset.mem_filter.mp hd
  have htrue : solSummand (emb n (d, true)) = pairLP (-radInt n d - 1) := by
    have hpow : ((-1 : LaurentPolynomial ℤ) ^ (2 * (n / d))) = 1 :=
      Even.neg_one_pow ⟨n / d, by ring⟩
    simp only [solSummand, emb, lenOf, offOf, pairLP]
    rw [hpow, one_mul]
  have hfalse : solSummand (emb n (d, false)) = -pairLP (radInt n d) := by
    have hpow : ((-1 : LaurentPolynomial ℤ) ^ d) = -1 := Odd.neg_one_pow ho
    simp only [solSummand, emb, lenOf, offOf, pairLP]
    rw [hpow, neg_one_mul]
  simp only [Fintype.univ_bool, Finset.sum_pair (show (true : Bool) ≠ false by decide),
    htrue, hfalse, sub_eq_add_neg]

/-- **$C_n(q)/q^n$ as a sum over the solutions of $h(h + 1 + 2a) = 2n$.** Let $n \ge 0$, let
$\bar P_n$ be the Kassel–Reutenauer polynomial, and write $C_n(q)/q^n$ for the Laurent polynomial
$(q - 2 + q^{-1})\,\bar P_n(q + q^{-1})$ in $\mathbb{Z}[q, q^{-1}]$. Then
$$\frac{C_n(q)}{q^n} = \sum_{(h, a)} (-1)^h \left(q^a + q^{-a}\right),$$
where the sum runs over the pairs of integers $(h, a)$ with $1 \le h \le 2n$, $-n \le a \le n$
and $h(h + 1 + 2a) = 2n$. Moreover, if $h, h'$ are positive integers and $a, a'$ are
integers with $h(h + 1 + 2a) = 2n$, $h'(h' + 1 + 2a') = 2n$ and $|a| = |a'|$, then $h = h'$
and $a = a'$.

For $n \ge 1$, every pair of integers $(h, a)$ with $h \ge 1$ and $h(h + 1 + 2a) = 2n$ satisfies
$h \le 2n$ and $|a| \le n$, so the sum runs over all such pairs.

The source's Lemma 5.2 is the special case $n \ge 1$. At $n = 0$ both sides of the identity are
$0$, since $\bar P_0 = 0$ by the library's convention and no $h$ satisfies $1 \le h \le 0$; and
the uniqueness claim holds because $h \ge 1$ and $h(h + 1 + 2a) = 0$ force $a < 0$.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Lemma 5.2
(`jis-2026-26.4.4-lem-22`). -/
public theorem kasselReutenauer_C_div_pow_eq_sum (n : ℕ) :
    (LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) *
        aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
          (kasselReutenauerPoly n) =
      ∑ p ∈ (Finset.Icc 1 (2 * n) ×ˢ Finset.Icc (-(n : ℤ)) n).filter
          (fun p : ℕ × ℤ => (p.1 : ℤ) * (p.1 + 1 + 2 * p.2) = 2 * n),
        (-1) ^ p.1 * (LaurentPolynomial.T p.2 + LaurentPolynomial.T (-p.2)) ∧
    ∀ h h' : ℕ, ∀ a a' : ℤ, 1 ≤ h → 1 ≤ h' → (h : ℤ) * (h + 1 + 2 * a) = 2 * n →
      (h' : ℤ) * (h' + 1 + 2 * a') = 2 * n → |a| = |a'| → h = h' ∧ a = a' := by
  constructor
  · rw [lhs_eq_oddDivisor_sum n, oddDivisor_sum_eq_index_sum n]
    refine Finset.sum_bij (fun p _ => emb n p) (fun p hp => emb_mem_solSet hp) ?_ ?_
      (fun p _ => rfl)
    · intro p hp q hq heq
      exact emb_injective (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hq).1 heq
    · intro q hq
      obtain ⟨p, hp, heq⟩ := emb_surjective hq
      exact ⟨p, hp, heq⟩
  · intro h h' a a' hh hh' e e' hab
    exact uniq_of_abs_eq hh hh' e e' hab

end MetaMathlibExt
