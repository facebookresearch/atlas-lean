/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.ArithmeticFunction.HBCCalibrating
public import MathlibExt.NumberTheory.ArithmeticFunction.HBCFirstElementBounds
public import MathlibExt.NumberTheory.ArithmeticFunction.HBCHalfPrimeProductBounds
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectDickson
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectMinFac
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSteuerwald
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectHBCAdmissible
public import MathlibExt.NumberTheory.ArithmeticFunction.HBCThreeQuarterProductBound

import MathlibExt.NumberTheory.EulerPrime
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.LucasPrimality

/-!
# McDaniel's exponent bound

* `MetaMathlibExt.oddPerfect_exists_six_le_factorization_of_lt`

We bound the least prime divisor using the size of the square part in Euler's form.
For each possible least prime we check a tree of forced divisors of the divisor sum.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Finset

private structure Candidate (N b : ℕ) : Prop where
  odd : Odd N
  perfect : N.Perfect
  least : N.minFac = b
  small : ∀ p ∈ N.primeFactors, N.factorization p < 6

private lemma exponents {N b : ℕ} (h : Candidate N b) :
    ∃ q, ∀ p ∈ N.primeFactors, N.factorization p = 2 ∨ N.factorization p = 4 ∨
      (p = q ∧ p % 4 = 1 ∧ (N.factorization p = 1 ∨ N.factorization p = 5)) := by
  obtain ⟨q, k, m, hq, he, hq4, hk, hc⟩ := euler_odd_perfect_form N h.odd h.perfect
  have hm : m ≠ 0 := by
    intro hz
    have := h.perfect.2
    simp [hz] at he
    omega
  refine ⟨q, fun p hp => ?_⟩
  have hpos : 0 < N.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
    (by simpa only [Nat.support_factorization] using hp : p ∈ N.factorization.support))
  have hlt := h.small p hp
  have hf : N.factorization p = k * q.factorization p + 2 * m.factorization p := by
    rw [he, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm),
      Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow]
    simp
  by_cases e : p = q
  · subst p
    rw [hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd
      (hq.coprime_iff_not_dvd.mp hc)] at hf
    change k % 4 = 1 at hk
    exact .inr (.inr ⟨rfl, hq4, by omega⟩)
  · rw [hq.factorization] at hf
    simp [Ne.symm e] at hf
    omega

private lemma least_bound {N b : ℕ} (h : Candidate N b) (hlt : N < 10 ^ 9118) :
    b < 700 := by
  by_contra! hb
  have hm := oddPerfect_minFac_lt N h.odd h.perfect
  rw [h.least] at hm
  have hc : 1626 ≤ N.primeFactors.card := by
    have hb' : (700 : ℚ) ≤ b := by exact_mod_cast hb
    have : (1625 : ℚ) < N.primeFactors.card := by linarith
    exact Nat.succ_le_of_lt (show 1625 < N.primeFactors.card by exact_mod_cast this)
  obtain ⟨q, hq⟩ := exponents h
  have hc' : 1625 ≤ (N.primeFactors.erase q).card := by
    by_cases he : q ∈ N.primeFactors
    · rw [card_erase_of_mem he]; omega
    rw [erase_eq_of_notMem he]
    omega
  apply hlt.not_ge
  calc
    10 ^ 9118 ≤ (700 ^ 2 : ℕ) ^ 1625 := by decide +kernel
    _ ≤ (700 ^ 2 : ℕ) ^ (N.primeFactors.erase q).card :=
      Nat.pow_le_pow_right (by decide) hc'
    _ = ∏ _p ∈ N.primeFactors.erase q, (700 ^ 2 : ℕ) := by rw [prod_const]
    _ ≤ ∏ p ∈ N.primeFactors.erase q, p ^ N.factorization p := by
      apply prod_le_prod
      intro p hp
      obtain ⟨hne, hmem⟩ := mem_erase.mp hp
      obtain ⟨hp', hd, -⟩ := Nat.mem_primeFactors.mp hmem
      have hbp := hb.trans (h.least ▸ Nat.minFac_le_of_dvd hp'.one_lt hd : b ≤ p)
      have := hq p hmem
      exact (Nat.pow_le_pow_left hbp 2).trans (Nat.pow_le_pow_right hp'.pos (by grind))
    _ ≤ ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
      apply prod_le_prod_of_subset_of_one_le (erase_subset _ _)
      intro p hp _
      exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    _ = N := (Nat.prod_primeFactors_pow_factorization h.perfect.2.ne').symm

-- P is a product of full prime powers of N and Q is its divisor sum.
private def State (N P Q : ℕ) : Prop :=
  ∃ R, N = P * R ∧ P.Coprime R ∧ (∑ i ∈ P.divisors, i) = Q

private lemma limits {N b P Q : ℕ} (h : Candidate N b) (s : State N P Q) :
    Q ∣ 2 * N ∧ Q ≤ 2 * P ∧ ∀ d, d ∣ Q → d ∣ P ^ 6 → d ∣ 2 * P := by
  obtain ⟨R, he, hc, hs⟩ := s
  have eq := (Nat.perfect_iff_sum_divisors_eq_two_mul h.perfect.2).mp h.perfect
  rw [he, hc.sum_divisors_mul, hs, ← mul_assoc] at eq
  have hr : R ≠ 0 := by
    intro hz
    have := h.perfect.2
    simp [hz] at he
    omega
  refine ⟨⟨_, by rw [he, ← mul_assoc, ← eq]⟩, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hr)
    rw [← eq]
    exact Nat.mul_le_mul_left _ (single_le_sum (fun i _ => Nat.zero_le i)
      (Nat.mem_divisors.mpr ⟨dvd_refl R, hr⟩))
  · intro d hd hpow
    exact ((hc.pow_left 6).of_dvd_left hpow).dvd_of_dvd_mul_right
      (eq ▸ dvd_mul_of_dvd_left hd (∑ i ∈ R.divisors, i) :
        d ∣ 2 * P * R)

private def geom (p e : ℕ) := ∑ i ∈ range (e + 1), p ^ i

private lemma extend {N P Q p : ℕ} (hn : N ≠ 0) (s : State N P Q)
    (hp : p.Prime) (hf : ¬p ∣ P) :
    State N (P * p ^ N.factorization p) (Q * geom p (N.factorization p)) := by
  obtain ⟨R, he, hc, hs⟩ := s
  have hr : R ≠ 0 := right_ne_zero_of_mul (he ▸ hn : P * R ≠ 0)
  have ef : N.factorization p = R.factorization p := by
    rw [he, Nat.factorization_mul_of_coprime hc, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hf, zero_add]
  rw [ef]
  obtain ⟨t, ht⟩ := Nat.ordProj_dvd R p
  change R = p ^ R.factorization p * t at ht
  have hpt : ¬p ∣ t := by
    intro hd
    apply Nat.pow_succ_factorization_not_dvd hr hp
    rw [pow_succ]
    exact (Nat.mul_dvd_mul_left (p ^ R.factorization p) hd).trans (dvd_of_eq ht.symm)
  have hc' := (hp.coprime_iff_not_dvd.mpr hf).symm.pow_right (R.factorization p)
  refine ⟨t, by rw [mul_assoc, ← ht, he], Nat.Coprime.mul_left
    (hc.of_dvd_right ⟨_, ht.trans (mul_comm _ _)⟩)
    ((hp.coprime_iff_not_dvd.mpr hpt).pow_left _), ?_⟩
  rw [hc'.sum_divisors_mul, hs, Nat.sum_divisors_prime_pow hp]
  rfl

-- A leaf records excess abundance, a forbidden smaller divisor, or excess multiplicity.
private inductive Chain where
  | stop (d : ℕ)
  | split (p : ℕ) (hp : p.Prime) (two four one five : Chain)

private def Chain.check (b P Q : ℕ) : Chain → Bool
  | .stop d => decide (2 * P < Q ∨ 4 ∣ Q ∨
      (d ∣ Q ∧ ((1 < d ∧ d < b ∧ d % 2 = 1) ∨ (d ∣ P ^ 6 ∧ ¬d ∣ 2 * P))))
  | .split p _ t f u v => decide (2 < p ∧ ¬p ∣ P ∧ (p = b ∨ p ∣ Q)) &&
      t.check b (P * p ^ 2) (Q * geom p 2) &&
      f.check b (P * p ^ 4) (Q * geom p 4) &&
      (decide (p % 4 ≠ 1) || (u.check b (P * p) (Q * geom p 1) &&
        v.check b (P * p ^ 5) (Q * geom p 5)))

private lemma Chain.sound {N b : ℕ} (h : Candidate N b) (t : Chain) {P Q : ℕ}
    (s : State N P Q) (ok : t.check b P Q = true) : False := by
  induction t generalizing P Q with
  | stop d =>
    simp only [check, decide_eq_true_eq] at ok
    obtain ⟨hd, hle, hpow⟩ := limits h s
    rcases ok with hlt | h4 | ⟨hq, (⟨hd1, hdb, ho⟩ | ⟨ha, hn⟩)⟩
    · exact hlt.not_ge hle
    · obtain ⟨k, hk⟩ := h4.trans hd
      obtain ⟨j, hj⟩ := h.odd
      omega
    · have hc : d.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)
      have := Nat.minFac_le_of_dvd hd1 (hc.dvd_of_dvd_mul_left (hq.trans hd))
      rw [h.least] at this
      omega
    · exact hn (hpow d hq ha)
  | split p hp t f u v ht hf hu hv =>
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨hp2, hn, hd⟩, h2⟩, h4⟩, hodd⟩ := ok
    have hpn : p ∣ N := by
      rcases hd with hb | hd
      · rw [hb, ← h.least]
        exact Nat.minFac_dvd N
      · refine (hp.dvd_mul.mp (hd.trans (limits h s).1)).resolve_left fun he => ?_
        have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp he
        omega
    obtain ⟨q, he⟩ := exponents h
    have hnext := extend h.perfect.2.ne' s hp hn
    rcases he p (Nat.mem_primeFactors.mpr ⟨hp, hpn, h.perfect.2.ne'⟩) with
      e | e | ⟨-, hmod, e | e⟩
    · rw [e] at hnext
      exact ht hnext h2
    · rw [e] at hnext
      exact hf hnext h4
    · rw [e, pow_one] at hnext
      exact hu hnext (hodd.resolve_left (not_not.mpr hmod)).1
    · rw [e] at hnext
      exact hv hnext (hodd.resolve_left (not_not.mpr hmod)).2

-- Binary powering keeps the Lucas primality checks small even for large forced primes.
private def residue (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a ^ e
  | k + 1, e => (residue n a k (e / 2) ^ 2 * a ^ (e % 2)) % n

private lemma residue_cast (n a k e : ℕ) :
    (residue n a k e : ZMod n) = (a : ZMod n) ^ e := by
  induction k generalizing e with
  | zero => simp [residue]
  | succ k ih =>
    rw [residue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ih,
      ← pow_mul, ← pow_add, show e / 2 * 2 + e % 2 = e by omega]

private abbrev PrimeEntry := {p : ℕ // p.Prime}

private lemma certify (n a : ℕ) (fs : List PrimeEntry)
    (ok : (fs.map Subtype.val).prod = n - 1 ∧ residue n a 44 (n - 1) = 1 ∧
      (fs.all fun q => residue n a 44 ((n - 1) / q.val) % n != 1 % n) = true)
    (hn : 0 < n) : Nat.Prime n := by
  have : NeZero n := ⟨hn.ne'⟩
  apply lucas_primality n (a : ZMod n)
  · rw [← residue_cast n a 44, ok.2.1, Nat.cast_one]
  intro p hp hd
  rw [← ok.1] at hd
  obtain ⟨q, hq, hdq⟩ := hp.prime.exists_mem_multiset_dvd
    (s := ((fs.map Subtype.val) : Multiset ℕ)) hd
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (show q ∈ fs.map Subtype.val from hq)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp r.property).mp hdq
  have hne := List.all_eq_true.mp ok.2.2 r hr
  rw [← residue_cast n a 44]
  intro e
  have he := congrArg ZMod.val (e.trans (Nat.cast_one (R := ZMod n)).symm)
  rw [ZMod.val_natCast, ZMod.val_natCast] at he
  exact (bne_iff_ne.mp hne) he

private lemma pr2 : Nat.Prime 2 := by decide +kernel

private lemma pr3 : Nat.Prime 3 := by decide +kernel

private lemma pr5 : Nat.Prime 5 := by decide +kernel

private lemma pr7 : Nat.Prime 7 := by decide +kernel

private lemma pr11 : Nat.Prime 11 := by decide +kernel

private lemma pr13 : Nat.Prime 13 := by decide +kernel

private lemma pr17 : Nat.Prime 17 := by decide +kernel

private lemma pr19 : Nat.Prime 19 := by decide +kernel

private lemma pr23 : Nat.Prime 23 := by decide +kernel

private lemma pr29 : Nat.Prime 29 := by decide +kernel

private lemma pr31 : Nat.Prime 31 := by decide +kernel

private lemma pr37 : Nat.Prime 37 := by decide +kernel

private lemma pr41 : Nat.Prime 41 := by decide +kernel

private lemma pr43 : Nat.Prime 43 := by decide +kernel

private lemma pr47 : Nat.Prime 47 := by decide +kernel

private lemma pr53 : Nat.Prime 53 := by decide +kernel

private lemma pr59 : Nat.Prime 59 := by decide +kernel

private lemma pr61 : Nat.Prime 61 := by decide +kernel

private lemma pr67 : Nat.Prime 67 := by decide +kernel

private lemma pr71 : Nat.Prime 71 := by decide +kernel

private lemma pr73 : Nat.Prime 73 := by decide +kernel

private lemma pr79 : Nat.Prime 79 := by decide +kernel

private lemma pr83 : Nat.Prime 83 := by decide +kernel

private lemma pr89 : Nat.Prime 89 := by decide +kernel

private lemma pr97 : Nat.Prime 97 := by decide +kernel

private lemma pr101 : Nat.Prime 101 := by decide +kernel

private lemma pr103 : Nat.Prime 103 := by decide +kernel

private lemma pr107 : Nat.Prime 107 := by decide +kernel

private lemma pr109 : Nat.Prime 109 := by decide +kernel

private lemma pr113 : Nat.Prime 113 := by decide +kernel

private lemma pr127 : Nat.Prime 127 := by decide +kernel

private lemma pr131 : Nat.Prime 131 := by decide +kernel

private lemma pr137 : Nat.Prime 137 := by decide +kernel

private lemma pr139 : Nat.Prime 139 := by decide +kernel

private lemma pr149 : Nat.Prime 149 := by decide +kernel

private lemma pr151 : Nat.Prime 151 := by decide +kernel

private lemma pr157 : Nat.Prime 157 := by decide +kernel

private lemma pr163 : Nat.Prime 163 := by decide +kernel

private lemma pr167 : Nat.Prime 167 := by decide +kernel

private lemma pr173 : Nat.Prime 173 := by decide +kernel

private lemma pr179 : Nat.Prime 179 := by decide +kernel

private lemma pr181 : Nat.Prime 181 := by decide +kernel

private lemma pr191 : Nat.Prime 191 := by decide +kernel

private lemma pr193 : Nat.Prime 193 := by decide +kernel

private lemma pr197 : Nat.Prime 197 := by decide +kernel

private lemma pr199 : Nat.Prime 199 := by decide +kernel

private lemma pr211 : Nat.Prime 211 := by decide +kernel

private lemma pr223 : Nat.Prime 223 := by decide +kernel

private lemma pr227 : Nat.Prime 227 := by decide +kernel

private lemma pr229 : Nat.Prime 229 := by decide +kernel

private lemma pr233 : Nat.Prime 233 := by decide +kernel

private lemma pr239 : Nat.Prime 239 := by decide +kernel

private lemma pr241 : Nat.Prime 241 := by decide +kernel

private lemma pr251 : Nat.Prime 251 := by decide +kernel

private lemma pr257 : Nat.Prime 257 := by decide +kernel

private lemma pr263 : Nat.Prime 263 := by decide +kernel

private lemma pr269 : Nat.Prime 269 := by decide +kernel

private lemma pr271 : Nat.Prime 271 := by decide +kernel

private lemma pr277 : Nat.Prime 277 := by decide +kernel

private lemma pr281 : Nat.Prime 281 := by decide +kernel

private lemma pr283 : Nat.Prime 283 := by decide +kernel

private lemma pr293 : Nat.Prime 293 := by decide +kernel

private lemma pr307 : Nat.Prime 307 := by decide +kernel

private lemma pr311 : Nat.Prime 311 := by decide +kernel

private lemma pr313 : Nat.Prime 313 := by decide +kernel

private lemma pr317 : Nat.Prime 317 := by decide +kernel

private lemma pr331 : Nat.Prime 331 := by decide +kernel

private lemma pr337 : Nat.Prime 337 := by decide +kernel

private lemma pr347 : Nat.Prime 347 := by decide +kernel

private lemma pr349 : Nat.Prime 349 := by decide +kernel

private lemma pr353 : Nat.Prime 353 := by decide +kernel

private lemma pr359 : Nat.Prime 359 := by decide +kernel

private lemma pr367 : Nat.Prime 367 := by decide +kernel

private lemma pr373 : Nat.Prime 373 := by decide +kernel

private lemma pr379 : Nat.Prime 379 := by decide +kernel

private lemma pr383 : Nat.Prime 383 := by decide +kernel

private lemma pr389 : Nat.Prime 389 := by decide +kernel

private lemma pr397 : Nat.Prime 397 := by decide +kernel

private lemma pr401 : Nat.Prime 401 := by decide +kernel

private lemma pr409 : Nat.Prime 409 := by decide +kernel

private lemma pr419 : Nat.Prime 419 := by decide +kernel

private lemma pr421 : Nat.Prime 421 := by decide +kernel

private lemma pr431 : Nat.Prime 431 := by decide +kernel

private lemma pr433 : Nat.Prime 433 := by decide +kernel

private lemma pr439 : Nat.Prime 439 := by decide +kernel

private lemma pr443 : Nat.Prime 443 := by decide +kernel

private lemma pr449 : Nat.Prime 449 := by decide +kernel

private lemma pr457 : Nat.Prime 457 := by decide +kernel

private lemma pr461 : Nat.Prime 461 := by decide +kernel

private lemma pr463 : Nat.Prime 463 := by decide +kernel

private lemma pr467 : Nat.Prime 467 := by decide +kernel

private lemma pr479 : Nat.Prime 479 := by decide +kernel

private lemma pr487 : Nat.Prime 487 := by decide +kernel

private lemma pr491 : Nat.Prime 491 := by decide +kernel

private lemma pr499 : Nat.Prime 499 := by decide +kernel

private lemma pr503 : Nat.Prime 503 := by decide +kernel

private lemma pr509 : Nat.Prime 509 := by decide +kernel

private lemma pr521 : Nat.Prime 521 := by decide +kernel

private lemma pr523 : Nat.Prime 523 := by decide +kernel

private lemma pr541 : Nat.Prime 541 := by decide +kernel

private lemma pr547 : Nat.Prime 547 := by decide +kernel

private lemma pr557 : Nat.Prime 557 := by decide +kernel

private lemma pr563 : Nat.Prime 563 := by decide +kernel

private lemma pr569 : Nat.Prime 569 := by decide +kernel

private lemma pr571 : Nat.Prime 571 := by decide +kernel

private lemma pr577 : Nat.Prime 577 := by decide +kernel

private lemma pr587 : Nat.Prime 587 := by decide +kernel

private lemma pr593 : Nat.Prime 593 := by decide +kernel

private lemma pr599 : Nat.Prime 599 := by decide +kernel

private lemma pr601 : Nat.Prime 601 := by decide +kernel

private lemma pr607 : Nat.Prime 607 := by decide +kernel

private lemma pr613 : Nat.Prime 613 := by decide +kernel

private lemma pr617 : Nat.Prime 617 := by decide +kernel

private lemma pr619 : Nat.Prime 619 := by decide +kernel

private lemma pr631 : Nat.Prime 631 := by decide +kernel

private lemma pr641 : Nat.Prime 641 := by decide +kernel

private lemma pr643 : Nat.Prime 643 := by decide +kernel

private lemma pr647 : Nat.Prime 647 := by decide +kernel

private lemma pr653 : Nat.Prime 653 := by decide +kernel

private lemma pr659 : Nat.Prime 659 := by decide +kernel

private lemma pr661 : Nat.Prime 661 := by decide +kernel

private lemma pr673 : Nat.Prime 673 := by decide +kernel

private lemma pr677 : Nat.Prime 677 := by decide +kernel

private lemma pr683 : Nat.Prime 683 := by decide +kernel

private lemma pr691 : Nat.Prime 691 := by decide +kernel

private lemma pr701 : Nat.Prime 701 := by decide +kernel

private lemma pr751 : Nat.Prime 751 := by decide +kernel

private lemma pr761 : Nat.Prime 761 := by decide +kernel

private lemma pr769 : Nat.Prime 769 := by decide +kernel

private lemma pr811 : Nat.Prime 811 := by decide +kernel

private lemma pr823 : Nat.Prime 823 := by decide +kernel

private lemma pr839 : Nat.Prime 839 := by decide +kernel

private lemma pr853 : Nat.Prime 853 := by decide +kernel

private lemma pr881 : Nat.Prime 881 := by decide +kernel

private lemma pr907 : Nat.Prime 907 := by decide +kernel

private lemma pr911 : Nat.Prime 911 := by decide +kernel

private lemma pr947 : Nat.Prime 947 := by decide +kernel

private lemma pr991 : Nat.Prime 991 := by decide +kernel

private lemma pr1031 : Nat.Prime 1031 :=
  certify 1031 14 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨103, pr103⟩] (by decide +kernel) (by decide)

private lemma pr1033 : Nat.Prime 1033 :=
  certify 1033 5 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨43, pr43⟩] (by decide +kernel) (by
    decide)

private lemma pr1039 : Nat.Prime 1039 :=
  certify 1039 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨173, pr173⟩] (by decide +kernel) (by decide)

private lemma pr1049 : Nat.Prime 1049 :=
  certify 1049 3 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨131, pr131⟩] (by decide +kernel) (by decide)

private lemma pr1051 : Nat.Prime 1051 :=
  certify 1051 7 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨7, pr7⟩] (by decide +kernel) (by
    decide)

private lemma pr1061 : Nat.Prime 1061 :=
  certify 1061 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨53, pr53⟩] (by decide +kernel) (by decide)

private lemma pr1063 : Nat.Prime 1063 :=
  certify 1063 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨59, pr59⟩] (by decide +kernel) (by decide)

private lemma pr1069 : Nat.Prime 1069 :=
  certify 1069 6 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨89, pr89⟩] (by decide +kernel) (by decide)

private lemma pr1093 : Nat.Prime 1093 :=
  certify 1093 5 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨7, pr7⟩, ⟨13, pr13⟩] (by decide +kernel) (by
    decide)

private lemma pr1129 : Nat.Prime 1129 :=
  certify 1129 11 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨47, pr47⟩] (by decide +kernel) (by
    decide)

private lemma pr1151 : Nat.Prime 1151 :=
  certify 1151 17 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨23, pr23⟩] (by decide +kernel) (by decide)

private lemma pr1201 : Nat.Prime 1201 :=
  certify 1201 11 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨5, pr5⟩] (by
    decide +kernel) (by decide)

private lemma pr1289 : Nat.Prime 1289 :=
  certify 1289 6 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨7, pr7⟩, ⟨23, pr23⟩] (by decide +kernel) (by
    decide)

private lemma pr1291 : Nat.Prime 1291 :=
  certify 1291 2 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨43, pr43⟩] (by decide +kernel) (by decide)

private lemma pr1307 : Nat.Prime 1307 :=
  certify 1307 2 [⟨2, pr2⟩, ⟨653, pr653⟩] (by decide +kernel) (by decide)

private lemma pr1319 : Nat.Prime 1319 :=
  certify 1319 13 [⟨2, pr2⟩, ⟨659, pr659⟩] (by decide +kernel) (by decide)

private lemma pr1361 : Nat.Prime 1361 :=
  certify 1361 3 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨17, pr17⟩] (by
    decide +kernel) (by decide)

private lemma pr1429 : Nat.Prime 1429 :=
  certify 1429 6 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨7, pr7⟩, ⟨17, pr17⟩] (by decide +kernel) (by
    decide)

private lemma pr1433 : Nat.Prime 1433 :=
  certify 1433 3 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨179, pr179⟩] (by decide +kernel) (by decide)

private lemma pr1459 : Nat.Prime 1459 :=
  certify 1459 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩] (by
    decide +kernel) (by decide)

private lemma pr1531 : Nat.Prime 1531 :=
  certify 1531 2 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨17, pr17⟩] (by decide +kernel) (by
    decide)

private lemma pr1607 : Nat.Prime 1607 :=
  certify 1607 5 [⟨2, pr2⟩, ⟨11, pr11⟩, ⟨73, pr73⟩] (by decide +kernel) (by decide)

private lemma pr1613 : Nat.Prime 1613 :=
  certify 1613 3 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨13, pr13⟩, ⟨31, pr31⟩] (by decide +kernel) (by decide)

private lemma pr1723 : Nat.Prime 1723 :=
  certify 1723 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨7, pr7⟩, ⟨41, pr41⟩] (by decide +kernel) (by decide)

private lemma pr1777 : Nat.Prime 1777 :=
  certify 1777 5 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨37, pr37⟩] (by
    decide +kernel) (by decide)

private lemma pr1789 : Nat.Prime 1789 :=
  certify 1789 6 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨149, pr149⟩] (by decide +kernel) (by decide)

private lemma pr1831 : Nat.Prime 1831 :=
  certify 1831 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨61, pr61⟩] (by decide +kernel) (by decide)

private lemma pr1871 : Nat.Prime 1871 :=
  certify 1871 14 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨11, pr11⟩, ⟨17, pr17⟩] (by decide +kernel) (by decide)

private lemma pr2099 : Nat.Prime 2099 :=
  certify 2099 2 [⟨2, pr2⟩, ⟨1049, pr1049⟩] (by decide +kernel) (by decide)

private lemma pr2239 : Nat.Prime 2239 :=
  certify 2239 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨373, pr373⟩] (by decide +kernel) (by decide)

private lemma pr2243 : Nat.Prime 2243 :=
  certify 2243 2 [⟨2, pr2⟩, ⟨19, pr19⟩, ⟨59, pr59⟩] (by decide +kernel) (by decide)

private lemma pr2347 : Nat.Prime 2347 :=
  certify 2347 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨17, pr17⟩, ⟨23, pr23⟩] (by decide +kernel) (by decide)

private lemma pr2467 : Nat.Prime 2467 :=
  certify 2467 2 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨137, pr137⟩] (by decide +kernel) (by decide)

private lemma pr2543 : Nat.Prime 2543 :=
  certify 2543 5 [⟨2, pr2⟩, ⟨31, pr31⟩, ⟨41, pr41⟩] (by decide +kernel) (by decide)

private lemma pr2557 : Nat.Prime 2557 :=
  certify 2557 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨71, pr71⟩] (by decide +kernel) (by
    decide)

private lemma pr2621 : Nat.Prime 2621 :=
  certify 2621 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨131, pr131⟩] (by decide +kernel) (by decide)

private lemma pr2801 : Nat.Prime 2801 :=
  certify 2801 3 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨7, pr7⟩] (by
    decide +kernel) (by decide)

private lemma pr2971 : Nat.Prime 2971 :=
  certify 2971 10 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨11, pr11⟩] (by
    decide +kernel) (by decide)

private lemma pr3121 : Nat.Prime 3121 :=
  certify 3121 7 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨13, pr13⟩] (by
    decide +kernel) (by decide)

private lemma pr3187 : Nat.Prime 3187 :=
  certify 3187 2 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨59, pr59⟩] (by decide +kernel) (by
    decide)

private lemma pr3221 : Nat.Prime 3221 :=
  certify 3221 10 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨7, pr7⟩, ⟨23, pr23⟩] (by decide +kernel) (by
    decide)

private lemma pr3229 : Nat.Prime 3229 :=
  certify 3229 6 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨269, pr269⟩] (by decide +kernel) (by decide)

private lemma pr3391 : Nat.Prime 3391 :=
  certify 3391 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨113, pr113⟩] (by decide +kernel) (by decide)

private lemma pr3491 : Nat.Prime 3491 :=
  certify 3491 2 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨349, pr349⟩] (by decide +kernel) (by decide)

private lemma pr3541 : Nat.Prime 3541 :=
  certify 3541 7 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨59, pr59⟩] (by decide +kernel) (by
    decide)

private lemma pr3631 : Nat.Prime 3631 :=
  certify 3631 15 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨11, pr11⟩, ⟨11, pr11⟩] (by decide +kernel) (by
    decide)

private lemma pr3673 : Nat.Prime 3673 :=
  certify 3673 5 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨17, pr17⟩] (by
    decide +kernel) (by decide)

private lemma pr4177 : Nat.Prime 4177 :=
  certify 4177 5 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨29, pr29⟩] (by
    decide +kernel) (by decide)

private lemma pr4201 : Nat.Prime 4201 :=
  certify 4201 11 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨7, pr7⟩] (by
    decide +kernel) (by decide)

private lemma pr4271 : Nat.Prime 4271 :=
  certify 4271 7 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨7, pr7⟩, ⟨61, pr61⟩] (by decide +kernel) (by decide)

private lemma pr4549 : Nat.Prime 4549 :=
  certify 4549 6 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨379, pr379⟩] (by decide +kernel) (by decide)

private lemma pr4591 : Nat.Prime 4591 :=
  certify 4591 11 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨17, pr17⟩] (by
    decide +kernel) (by decide)

private lemma pr4751 : Nat.Prime 4751 :=
  certify 4751 19 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨19, pr19⟩] (by decide +kernel) (by
    decide)

private lemma pr4933 : Nat.Prime 4933 :=
  certify 4933 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨137, pr137⟩] (by decide +kernel) (by
    decide)

private lemma pr4957 : Nat.Prime 4957 :=
  certify 4957 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨7, pr7⟩, ⟨59, pr59⟩] (by decide +kernel) (by
    decide)

private lemma pr5113 : Nat.Prime 5113 :=
  certify 5113 19 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨71, pr71⟩] (by
    decide +kernel) (by decide)

private lemma pr5153 : Nat.Prime 5153 :=
  certify 5153 5 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨7, pr7⟩, ⟨23, pr23⟩] (by
    decide +kernel) (by decide)

private lemma pr6101 : Nat.Prime 6101 :=
  certify 6101 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨61, pr61⟩] (by decide +kernel) (by
    decide)

private lemma pr6917 : Nat.Prime 6917 :=
  certify 6917 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨7, pr7⟩, ⟨13, pr13⟩, ⟨19, pr19⟩] (by decide +kernel) (by
    decide)

private lemma pr7109 : Nat.Prime 7109 :=
  certify 7109 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨1777, pr1777⟩] (by decide +kernel) (by decide)

private lemma pr7151 : Nat.Prime 7151 :=
  certify 7151 7 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨11, pr11⟩, ⟨13, pr13⟩] (by decide +kernel) (by
    decide)

private lemma pr7673 : Nat.Prime 7673 :=
  certify 7673 3 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨7, pr7⟩, ⟨137, pr137⟩] (by decide +kernel) (by
    decide)

private lemma pr7793 : Nat.Prime 7793 :=
  certify 7793 3 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨487, pr487⟩] (by decide +kernel) (by
    decide)

private lemma pr8011 : Nat.Prime 8011 :=
  certify 8011 14 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨89, pr89⟩] (by decide +kernel) (by
    decide)

private lemma pr8317 : Nat.Prime 8317 :=
  certify 8317 6 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨7, pr7⟩, ⟨11, pr11⟩] (by
    decide +kernel) (by decide)

private lemma pr8647 : Nat.Prime 8647 :=
  certify 8647 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨11, pr11⟩, ⟨131, pr131⟩] (by decide +kernel) (by decide)

private lemma pr8951 : Nat.Prime 8951 :=
  certify 8951 13 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨179, pr179⟩] (by decide +kernel) (by decide)

private lemma pr9431 : Nat.Prime 9431 :=
  certify 9431 7 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨23, pr23⟩, ⟨41, pr41⟩] (by decide +kernel) (by decide)

private lemma pr10037 : Nat.Prime 10037 :=
  certify 10037 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨13, pr13⟩, ⟨193, pr193⟩] (by decide +kernel) (by decide)

private lemma pr10303 : Nat.Prime 10303 :=
  certify 10303 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨17, pr17⟩, ⟨101, pr101⟩] (by decide +kernel) (by decide)

private lemma pr11251 : Nat.Prime 11251 :=
  certify 11251 13 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨5, pr5⟩] (by
    decide +kernel) (by decide)

private lemma pr12011 : Nat.Prime 12011 :=
  certify 12011 2 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨1201, pr1201⟩] (by decide +kernel) (by decide)

private lemma pr12373 : Nat.Prime 12373 :=
  certify 12373 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨1031, pr1031⟩] (by decide +kernel) (by decide)

private lemma pr12829 : Nat.Prime 12829 :=
  certify 12829 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨1069, pr1069⟩] (by decide +kernel) (by decide)

private lemma pr13441 : Nat.Prime 13441 :=
  certify 13441 11 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3,
    pr3⟩, ⟨5, pr5⟩, ⟨7, pr7⟩] (by decide +kernel) (by decide)

private lemma pr13913 : Nat.Prime 13913 :=
  certify 13913 3 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨37, pr37⟩, ⟨47, pr47⟩] (by decide +kernel) (by
    decide)

private lemma pr14029 : Nat.Prime 14029 :=
  certify 14029 6 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨7, pr7⟩, ⟨167, pr167⟩] (by decide +kernel) (by
    decide)

private lemma pr14083 : Nat.Prime 14083 :=
  certify 14083 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨2347, pr2347⟩] (by decide +kernel) (by decide)

private lemma pr15121 : Nat.Prime 15121 :=
  certify 15121 11 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5,
    pr5⟩, ⟨7, pr7⟩] (by decide +kernel) (by decide)

private lemma pr15761 : Nat.Prime 15761 :=
  certify 15761 3 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨197, pr197⟩] (by
    decide +kernel) (by decide)

private lemma pr16369 : Nat.Prime 16369 :=
  certify 16369 7 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨11, pr11⟩, ⟨31, pr31⟩] (by
    decide +kernel) (by decide)

private lemma pr16481 : Nat.Prime 16481 :=
  certify 16481 6 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨103, pr103⟩] (by
    decide +kernel) (by decide)

private lemma pr17293 : Nat.Prime 17293 :=
  certify 17293 7 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨11, pr11⟩, ⟨131, pr131⟩] (by decide +kernel) (by
    decide)

private lemma pr17351 : Nat.Prime 17351 :=
  certify 17351 11 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨347, pr347⟩] (by decide +kernel) (by decide)

private lemma pr17891 : Nat.Prime 17891 :=
  certify 17891 2 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨1789, pr1789⟩] (by decide +kernel) (by decide)

private lemma pr17911 : Nat.Prime 17911 :=
  certify 17911 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨199, pr199⟩] (by decide +kernel) (by
    decide)

private lemma pr18307 : Nat.Prime 18307 :=
  certify 18307 11 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨113, pr113⟩] (by
    decide +kernel) (by decide)

private lemma pr19073 : Nat.Prime 19073 :=
  certify 19073 3 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨149,
    pr149⟩] (by decide +kernel) (by decide)

private lemma pr21491 : Nat.Prime 21491 :=
  certify 21491 2 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨7, pr7⟩, ⟨307, pr307⟩] (by decide +kernel) (by decide)

private lemma pr21493 : Nat.Prime 21493 :=
  certify 21493 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨199, pr199⟩] (by
    decide +kernel) (by decide)

private lemma pr21787 : Nat.Prime 21787 :=
  certify 21787 23 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3631, pr3631⟩] (by decide +kernel) (by decide)

private lemma pr23311 : Nat.Prime 23311 :=
  certify 23311 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨7, pr7⟩, ⟨37, pr37⟩] (by
    decide +kernel) (by decide)

private lemma pr25301 : Nat.Prime 25301 :=
  certify 25301 3 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨11, pr11⟩, ⟨23, pr23⟩] (by
    decide +kernel) (by decide)

private lemma pr26881 : Nat.Prime 26881 :=
  certify 26881 11 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2,
    pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨7, pr7⟩] (by decide +kernel) (by decide)

private lemma pr28057 : Nat.Prime 28057 :=
  certify 28057 5 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨7, pr7⟩, ⟨167, pr167⟩] (by
    decide +kernel) (by decide)

private lemma pr28411 : Nat.Prime 28411 :=
  certify 28411 2 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨947, pr947⟩] (by decide +kernel) (by decide)

private lemma pr30103 : Nat.Prime 30103 :=
  certify 30103 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨29, pr29⟩, ⟨173, pr173⟩] (by decide +kernel) (by decide)

private lemma pr30241 : Nat.Prime 30241 :=
  certify 30241 11 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3,
    pr3⟩, ⟨5, pr5⟩, ⟨7, pr7⟩] (by decide +kernel) (by decide)

private lemma pr30941 : Nat.Prime 30941 :=
  certify 30941 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨7, pr7⟩, ⟨13, pr13⟩, ⟨17, pr17⟩] (by
    decide +kernel) (by decide)

private lemma pr32441 : Nat.Prime 32441 :=
  certify 32441 3 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨811, pr811⟩] (by decide +kernel) (by
    decide)

private lemma pr33151 : Nat.Prime 33151 :=
  certify 33151 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨13, pr13⟩, ⟨17, pr17⟩] (by
    decide +kernel) (by decide)

private lemma pr38069 : Nat.Prime 38069 :=
  certify 38069 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨31, pr31⟩, ⟨307, pr307⟩] (by decide +kernel) (by decide)

private lemma pr39209 : Nat.Prime 39209 :=
  certify 39209 3 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨13, pr13⟩, ⟨13, pr13⟩, ⟨29, pr29⟩] (by
    decide +kernel) (by decide)

private lemma pr44371 : Nat.Prime 44371 :=
  certify 44371 2 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨17, pr17⟩, ⟨29, pr29⟩] (by
    decide +kernel) (by decide)

private lemma pr49201 : Nat.Prime 49201 :=
  certify 49201 7 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨41,
    pr41⟩] (by decide +kernel) (by decide)

private lemma pr50993 : Nat.Prime 50993 :=
  certify 50993 3 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3187, pr3187⟩] (by decide +kernel) (by
    decide)

private lemma pr65437 : Nat.Prime 65437 :=
  certify 65437 6 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨7, pr7⟩, ⟨19, pr19⟩, ⟨41, pr41⟩] (by
    decide +kernel) (by decide)

private lemma pr67231 : Nat.Prime 67231 :=
  certify 67231 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨83, pr83⟩] (by
    decide +kernel) (by decide)

private lemma pr67271 : Nat.Prime 67271 :=
  certify 67271 14 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨7, pr7⟩, ⟨31, pr31⟩, ⟨31, pr31⟩] (by decide +kernel) (by
    decide)

private lemma pr79153 : Nat.Prime 79153 :=
  certify 79153 10 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨17, pr17⟩, ⟨97, pr97⟩] (by
    decide +kernel) (by decide)

private lemma pr86143 : Nat.Prime 86143 :=
  certify 86143 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨7, pr7⟩, ⟨7, pr7⟩, ⟨293, pr293⟩] (by decide +kernel) (by
    decide)

private lemma pr88741 : Nat.Prime 88741 :=
  certify 88741 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨17, pr17⟩, ⟨29, pr29⟩] (by
    decide +kernel) (by decide)

private lemma pr96581 : Nat.Prime 96581 :=
  certify 96581 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨11, pr11⟩, ⟨439, pr439⟩] (by decide +kernel) (by
    decide)

private lemma pr96911 : Nat.Prime 96911 :=
  certify 96911 11 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨11, pr11⟩, ⟨881, pr881⟩] (by decide +kernel) (by decide)

private lemma pr98887 : Nat.Prime 98887 :=
  certify 98887 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨16481, pr16481⟩] (by decide +kernel) (by decide)

private lemma pr102451 : Nat.Prime 102451 :=
  certify 102451 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨683, pr683⟩] (by decide +kernel) (by
    decide)

private lemma pr113233 : Nat.Prime 113233 :=
  certify 113233 5 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨7, pr7⟩, ⟨337, pr337⟩] (by
    decide +kernel) (by decide)

private lemma pr125731 : Nat.Prime 125731 :=
  certify 125731 11 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨11, pr11⟩, ⟨127, pr127⟩] (by
    decide +kernel) (by decide)

private lemma pr128291 : Nat.Prime 128291 :=
  certify 128291 2 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨12829, pr12829⟩] (by decide +kernel) (by decide)

private lemma pr134341 : Nat.Prime 134341 :=
  certify 134341 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨2239, pr2239⟩] (by decide +kernel)
    (by decide)

private lemma pr142591 : Nat.Prime 142591 :=
  certify 142591 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨7, pr7⟩, ⟨7, pr7⟩, ⟨97, pr97⟩] (by
    decide +kernel) (by decide)

private lemma pr147073 : Nat.Prime 147073 :=
  certify 147073 5 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3,
    pr3⟩, ⟨383, pr383⟩] (by decide +kernel) (by decide)

private lemma pr169691 : Nat.Prime 169691 :=
  certify 169691 2 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨71, pr71⟩, ⟨239, pr239⟩] (by decide +kernel) (by decide)

private lemma pr171559 : Nat.Prime 171559 :=
  certify 171559 6 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨353, pr353⟩] (by
    decide +kernel) (by decide)

private lemma pr190537 : Nat.Prime 190537 :=
  certify 190537 37 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨17, pr17⟩, ⟨467, pr467⟩] (by
    decide +kernel) (by decide)

private lemma pr202519 : Nat.Prime 202519 :=
  certify 202519 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨11251, pr11251⟩] (by decide +kernel) (by
    decide)

private lemma pr214507 : Nat.Prime 214507 :=
  certify 214507 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨17, pr17⟩, ⟨701, pr701⟩] (by decide +kernel)
    (by decide)

private lemma pr240059 : Nat.Prime 240059 :=
  certify 240059 2 [⟨2, pr2⟩, ⟨7, pr7⟩, ⟨13, pr13⟩, ⟨1319, pr1319⟩] (by decide +kernel) (by
    decide)

private lemma pr292561 : Nat.Prime 292561 :=
  certify 292561 7 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨23, pr23⟩, ⟨53,
    pr53⟩] (by decide +kernel) (by decide)

private lemma pr371951 : Nat.Prime 371951 :=
  certify 371951 13 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨43, pr43⟩, ⟨173, pr173⟩] (by decide +kernel)
    (by decide)

private lemma pr377011 : Nat.Prime 377011 :=
  certify 377011 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨59, pr59⟩, ⟨71, pr71⟩] (by
    decide +kernel) (by decide)

private lemma pr384481 : Nat.Prime 384481 :=
  certify 384481 7 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3,
    pr3⟩, ⟨5, pr5⟩, ⟨89, pr89⟩] (by decide +kernel) (by decide)

private lemma pr400313 : Nat.Prime 400313 :=
  certify 400313 3 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨11, pr11⟩, ⟨4549, pr4549⟩] (by decide +kernel)
    (by decide)

private lemma pr459007 : Nat.Prime 459007 :=
  certify 459007 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨113, pr113⟩, ⟨677, pr677⟩] (by decide +kernel) (by
    decide)

private lemma pr492103 : Nat.Prime 492103 :=
  certify 492103 23 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨13, pr13⟩, ⟨701, pr701⟩] (by
    decide +kernel) (by decide)

private lemma pr579281 : Nat.Prime 579281 :=
  certify 579281 11 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨13, pr13⟩, ⟨557, pr557⟩]
    (by decide +kernel) (by decide)

private lemma pr603791 : Nat.Prime 603791 :=
  certify 603791 11 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨11, pr11⟩, ⟨11, pr11⟩, ⟨499, pr499⟩] (by decide +kernel)
    (by decide)

private lemma pr732541 : Nat.Prime 732541 :=
  certify 732541 10 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨29, pr29⟩, ⟨421, pr421⟩] (by
    decide +kernel) (by decide)

private lemma pr830833 : Nat.Prime 830833 :=
  certify 830833 15 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨19, pr19⟩, ⟨911, pr911⟩]
    (by decide +kernel) (by decide)

private lemma pr1192753 : Nat.Prime 1192753 :=
  certify 1192753 5 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨11,
    pr11⟩, ⟨251, pr251⟩] (by decide +kernel) (by decide)

private lemma pr1421801 : Nat.Prime 1421801 :=
  certify 1421801 7 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨7109, pr7109⟩] (by
    decide +kernel) (by decide)

private lemma pr1529791 : Nat.Prime 1529791 :=
  certify 1529791 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨50993, pr50993⟩] (by decide +kernel) (by
    decide)

private lemma pr1963111 : Nat.Prime 1963111 :=
  certify 1963111 6 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨65437, pr65437⟩] (by decide +kernel) (by
    decide)

private lemma pr3500201 : Nat.Prime 3500201 :=
  certify 3500201 3 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨11, pr11⟩, ⟨37, pr37⟩,
    ⟨43, pr43⟩] (by decide +kernel) (by decide)

private lemma pr3834091 : Nat.Prime 3834091 :=
  certify 3834091 2 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨13, pr13⟩, ⟨29, pr29⟩, ⟨113, pr113⟩]
    (by decide +kernel) (by decide)

private lemma pr6294091 : Nat.Prime 6294091 :=
  certify 6294091 10 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨11, pr11⟩, ⟨19073, pr19073⟩] (by
    decide +kernel) (by decide)

private lemma pr6579439 : Nat.Prime 6579439 :=
  certify 6579439 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨839, pr839⟩, ⟨1307, pr1307⟩] (by decide +kernel) (by
    decide)

private lemma pr9065531 : Nat.Prime 9065531 :=
  certify 9065531 2 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨109, pr109⟩, ⟨8317, pr8317⟩] (by decide +kernel) (by
    decide)

private lemma pr10332211 : Nat.Prime 10332211 :=
  certify 10332211 2 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨7, pr7⟩, ⟨49201, pr49201⟩] (by
    decide +kernel) (by decide)

private lemma pr10378063 : Nat.Prime 10378063 :=
  certify 10378063 11 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨179, pr179⟩, ⟨3221, pr3221⟩] (by
    decide +kernel) (by decide)

private lemma pr11827061 : Nat.Prime 11827061 :=
  certify 11827061 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨7, pr7⟩, ⟨23, pr23⟩, ⟨3673, pr3673⟩] (by
    decide +kernel) (by decide)

private lemma pr12190573 : Nat.Prime 12190573 :=
  certify 12190573 7 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨97, pr97⟩, ⟨3491, pr3491⟩] (by
    decide +kernel) (by decide)

private lemma pr15306233 : Nat.Prime 15306233 :=
  certify 15306233 3 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨853, pr853⟩, ⟨2243, pr2243⟩] (by
    decide +kernel) (by decide)

private lemma pr21472771 : Nat.Prime 21472771 :=
  certify 21472771 13 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨11, pr11⟩, ⟨31, pr31⟩, ⟨2099, pr2099⟩] (by
    decide +kernel) (by decide)

private lemma pr22199431 : Nat.Prime 22199431 :=
  certify 22199431 7 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨11, pr11⟩, ⟨67271, pr67271⟩] (by
    decide +kernel) (by decide)

private lemma pr22576753 : Nat.Prime 22576753 :=
  certify 22576753 7 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨11,
    pr11⟩, ⟨4751, pr4751⟩] (by decide +kernel) (by decide)

private lemma pr25524791 : Nat.Prime 25524791 :=
  certify 25524791 13 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨19, pr19⟩, ⟨134341, pr134341⟩] (by decide +kernel) (by
    decide)

private lemma pr28792661 : Nat.Prime 28792661 :=
  certify 28792661 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨13, pr13⟩, ⟨37, pr37⟩, ⟨41, pr41⟩, ⟨73,
    pr73⟩] (by decide +kernel) (by decide)

private lemma pr35601773 : Nat.Prime 35601773 :=
  certify 35601773 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨227, pr227⟩, ⟨39209, pr39209⟩] (by decide +kernel) (by
    decide)

private lemma pr39449441 : Nat.Prime 39449441 :=
  certify 39449441 7 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨79, pr79⟩,
    ⟨3121, pr3121⟩] (by decide +kernel) (by decide)

private lemma pr45869891 : Nat.Prime 45869891 :=
  certify 45869891 2 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨11, pr11⟩, ⟨11, pr11⟩, ⟨167, pr167⟩, ⟨227, pr227⟩] (by
    decide +kernel) (by decide)

private lemma pr48037081 : Nat.Prime 48037081 :=
  certify 48037081 17 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨7, pr7⟩, ⟨13, pr13⟩,
    ⟨53, pr53⟩, ⟨83, pr83⟩] (by decide +kernel) (by decide)

private lemma pr58044391 : Nat.Prime 58044391 :=
  certify 58044391 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨83, pr83⟩, ⟨23311, pr23311⟩] (by
    decide +kernel) (by decide)

private lemma pr68053211 : Nat.Prime 68053211 :=
  certify 68053211 6 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨17, pr17⟩, ⟨400313, pr400313⟩] (by decide +kernel) (by
    decide)

private lemma pr69617111 : Nat.Prime 69617111 :=
  certify 69617111 11 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨29, pr29⟩, ⟨240059, pr240059⟩] (by decide +kernel) (by
    decide)

private lemma pr262209281 : Nat.Prime 262209281 :=
  certify 262209281 3 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2,
    pr2⟩, ⟨5, pr5⟩, ⟨127, pr127⟩, ⟨1613, pr1613⟩] (by decide +kernel) (by decide)

private lemma pr366340651 : Nat.Prime 366340651 :=
  certify 366340651 2 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨13, pr13⟩, ⟨17, pr17⟩, ⟨43, pr43⟩,
    ⟨257, pr257⟩] (by decide +kernel) (by decide)

private lemma pr459186991 : Nat.Prime 459186991 :=
  certify 459186991 6 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨15306233, pr15306233⟩] (by decide +kernel)
    (by decide)

private lemma pr565364923 : Nat.Prime 565364923 :=
  certify 565364923 2 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨79, pr79⟩, ⟨1192753, pr1192753⟩] (by decide +kernel)
    (by decide)

private lemma pr989955251 : Nat.Prime 989955251 :=
  certify 989955251 2 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨41, pr41⟩, ⟨96581, pr96581⟩] (by
    decide +kernel) (by decide)

private lemma pr1011185971 : Nat.Prime 1011185971 :=
  certify 1011185971 2 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨1039, pr1039⟩, ⟨32441, pr32441⟩] (by
    decide +kernel) (by decide)

private lemma pr1351141711 : Nat.Prime 1351141711 :=
  certify 1351141711 21 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨569, pr569⟩, ⟨79153, pr79153⟩] (by
    decide +kernel) (by decide)

private lemma pr1394714501 : Nat.Prime 1394714501 :=
  certify 1394714501 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨97, pr97⟩, ⟨149,
    pr149⟩, ⟨193, pr193⟩] (by decide +kernel) (by decide)

private lemma pr1445413861 : Nat.Prime 1445413861 :=
  certify 1445413861 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨11, pr11⟩, ⟨59, pr59⟩,
    ⟨12373, pr12373⟩] (by decide +kernel) (by decide)

private lemma pr1638258961 : Nat.Prime 1638258961 :=
  certify 1638258961 7 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨13, pr13⟩,
    ⟨13, pr13⟩, ⟨13, pr13⟩, ⟨13, pr13⟩, ⟨239, pr239⟩] (by decide +kernel) (by decide)

private lemma pr2666986681 : Nat.Prime 2666986681 :=
  certify 2666986681 11 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨19, pr19⟩, ⟨227,
    pr227⟩, ⟨5153, pr5153⟩] (by decide +kernel) (by decide)

private lemma pr3276517921 : Nat.Prime 3276517921 :=
  certify 3276517921 19 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩,
    ⟨13, pr13⟩, ⟨13, pr13⟩, ⟨13, pr13⟩, ⟨13, pr13⟩, ⟨239, pr239⟩] (by decide +kernel) (by decide)

private lemma pr4802611441 : Nat.Prime 4802611441 :=
  certify 4802611441 29 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨11, pr11⟩,
    ⟨263, pr263⟩, ⟨6917, pr6917⟩] (by decide +kernel) (by decide)

private lemma pr5908670381 : Nat.Prime 5908670381 :=
  certify 5908670381 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨139, pr139⟩, ⟨277, pr277⟩, ⟨7673, pr7673⟩]
    (by decide +kernel) (by decide)

private lemma pr7671019621 : Nat.Prime 7671019621 :=
  certify 7671019621 13 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨11, pr11⟩, ⟨61, pr61⟩, ⟨190537,
    pr190537⟩] (by decide +kernel) (by decide)

private lemma pr12936304421 : Nat.Prime 12936304421 :=
  certify 12936304421 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨13, pr13⟩, ⟨13, pr13⟩, ⟨41, pr41⟩, ⟨277,
    pr277⟩, ⟨337, pr337⟩] (by decide +kernel) (by decide)

private lemma pr13080080081 : Nat.Prime 13080080081 :=
  certify 13080080081 3 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨71, pr71⟩, ⟨1433,
    pr1433⟩, ⟨1607, pr1607⟩] (by decide +kernel) (by decide)

private lemma pr16020797851 : Nat.Prime 16020797851 :=
  certify 16020797851 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨35601773, pr35601773⟩]
    (by decide +kernel) (by decide)

private lemma pr16656709681 : Nat.Prime 16656709681 :=
  certify 16656709681 14 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5, pr5⟩,
    ⟨13, pr13⟩, ⟨359, pr359⟩, ⟨4957, pr4957⟩] (by decide +kernel) (by decide)

private lemma pr19408913261 : Nat.Prime 19408913261 :=
  certify 19408913261 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨11, pr11⟩, ⟨17, pr17⟩, ⟨373, pr373⟩,
    ⟨13913, pr13913⟩] (by decide +kernel) (by decide)

private lemma pr24903325661 : Nat.Prime 24903325661 :=
  certify 24903325661 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨199, pr199⟩, ⟨397, pr397⟩, ⟨15761,
    pr15761⟩] (by decide +kernel) (by decide)

private lemma pr37226181521 : Nat.Prime 37226181521 :=
  certify 37226181521 15 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨11, pr11⟩, ⟨173,
    pr173⟩, ⟨439, pr439⟩, ⟨557, pr557⟩] (by decide +kernel) (by decide)

private lemma pr43713558101 : Nat.Prime 43713558101 :=
  certify 43713558101 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨229, pr229⟩, ⟨457, pr457⟩,
    ⟨4177, pr4177⟩] (by decide +kernel) (by decide)

private lemma pr52753304641 : Nat.Prime 52753304641 :=
  certify 52753304641 19 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩,
    ⟨5, pr5⟩, ⟨89, pr89⟩, ⟨479, pr479⟩, ⟨1289, pr1289⟩] (by decide +kernel) (by decide)

private lemma pr64141071121 : Nat.Prime 64141071121 :=
  certify 64141071121 17 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5, pr5⟩,
    ⟨7, pr7⟩, ⟨503, pr503⟩, ⟨25301, pr25301⟩] (by decide +kernel) (by decide)

private lemma pr96427561501 : Nat.Prime 96427561501 :=
  certify 96427561501 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨5, pr5⟩, ⟨5, pr5⟩,
    ⟨17, pr17⟩, ⟨31, pr31⟩, ⟨73, pr73⟩, ⟨557, pr557⟩] (by decide +kernel) (by decide)

private lemma pr100648118041 : Nat.Prime 100648118041 :=
  certify 100648118041 17 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨29, pr29⟩, ⟨47,
    pr47⟩, ⟨563, pr563⟩, ⟨1093, pr1093⟩] (by decide +kernel) (by decide)

private lemma pr145159381141 : Nat.Prime 145159381141 :=
  certify 145159381141 2 [⟨2, pr2⟩, ⟨2, pr2⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨103, pr103⟩, ⟨617, pr617⟩,
    ⟨38069, pr38069⟩] (by decide +kernel) (by decide)

private lemma pr1097805557839 : Nat.Prime 1097805557839 :=
  certify 1097805557839 3 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨11, pr11⟩, ⟨83, pr83⟩, ⟨131, pr131⟩, ⟨1529791,
    pr1529791⟩] (by decide +kernel) (by decide)

private lemma pr1957650063931 : Nat.Prime 1957650063931 :=
  certify 1957650063931 2 [⟨2, pr2⟩, ⟨3, pr3⟩, ⟨3, pr3⟩, ⟨5, pr5⟩, ⟨11, pr11⟩, ⟨107, pr107⟩,
    ⟨1129, pr1129⟩, ⟨16369, pr16369⟩] (by decide +kernel) (by decide)

private lemma pr8079064749671 : Nat.Prime 8079064749671 :=
  certify 8079064749671 11 [⟨2, pr2⟩, ⟨5, pr5⟩, ⟨1429, pr1429⟩, ⟨565364923, pr565364923⟩] (by
    decide +kernel) (by decide)

private def z := Chain.stop 0
private def s := Chain.stop
private def pair (p : ℕ) (hp : p.Prime) (t f : Chain) := Chain.split p hp t f z z
private def fork := Chain.split

private def Excluded (b : ℕ) := ∀ N, ¬Candidate N b

private lemma exclude (b : ℕ) (t : Chain) (ok : t.check b 1 1 = true) : Excluded b := by
  intro N h
  exact t.sound h ⟨N, by simp, by simp, by simp⟩ ok

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude3 : Excluded 3 :=
  exclude 3 (pair 3 pr3 (fork 13 pr13 (fork 61 pr61 (fork 97 pr97 (s 27) (pair 11 pr11 (pair 7 pr7
    z z) (pair 31 pr31 (s 27) (pair 17351 pr17351 (s 2197) (fork 5 pr5 z z z z)))) (pair 7 pr7 (s
    27) (pair 2801 pr2801 (pair 37 pr37 (s 27) (pair 11 pr11 z z)) (pair 5 pr5 z z))) (s 27))
    (pair 131 pr131 (pair 21491 pr21491 (fork 5 pr5 (pair 31 pr31 z z) z (pair 421 pr421 (s 27) (s
    25)) z) (pair 31 pr31 (pair 331 pr331 (s 27) (pair 1011185971 pr1011185971 (s 27) (pair 11
    pr11 (pair 7 pr7 z z) (fork 5 pr5 z z z z)))) (pair 11 pr11 (pair 7 pr7 z z) (pair 17351
    pr17351 (pair 1063 pr1063 (pair 21787 pr21787 (s 27) (pair 491 pr491 (pair 67231 pr67231 (s
    27) (pair 751 pr751 (s 27) (pair 125731 pr125731 (s 27) (pair 96911 pr96911 (s 2197) (pair
    2971 pr2971 (s 27) (pair 331 pr331 (s 27) (pair 377011 pr377011 (s 27) (pair 25524791
    pr25524791 (pair 1011185971 pr1011185971 (s 2197) (pair 16020797851 pr16020797851 (s 27) (s
    161051))) (pair 1011185971 pr1011185971 (s 2197) (pair 16020797851 pr16020797851 (s 27) (s
    161051))))))))))) (pair 191 pr191 (s 2197) (pair 1871 pr1871 (pair 7 pr7 z z) (pair 71 pr71
    (pair 151 pr151 (s 27) (pair 67231 pr67231 (s 27) (pair 751 pr751 (s 27) (pair 125731 pr125731
    (s 27) (pair 96911 pr96911 (s 2197) (pair 2971 pr2971 (s 27) (pair 331 pr331 (s 27) (pair
    377011 pr377011 (s 27) (pair 603791 pr603791 (pair 25524791 pr25524791 (pair 1011185971
    pr1011185971 (s 2197) (pair 16020797851 pr16020797851 (s 27) (s 161051))) (pair 1011185971
    pr1011185971 (s 2197) (pair 16020797851 pr16020797851 (s 27) (s 161051)))) (pair 25524791
    pr25524791 (pair 1011185971 pr1011185971 (s 2197) (pair 16020797851 pr16020797851 (s 27) (s
    161051))) (pair 1011185971 pr1011185971 (s 2197) (pair 16020797851 pr16020797851 (s 27) (s
    161051))))))))))))) (pair 151 pr151 (s 27) (pair 211 pr211 (s 2197) (pair 67231 pr67231 (s 27)
    (pair 751 pr751 (s 27) (pair 125731 pr125731 (s 27) (pair 96911 pr96911 (s 2197) (pair 2971
    pr2971 (s 27) (pair 331 pr331 (s 27) (pair 377011 pr377011 (s 27) (pair 603791 pr603791 (pair
    25524791 pr25524791 (pair 1011185971 pr1011185971 (s 2197) (s 161051)) (pair 1011185971
    pr1011185971 (s 2197) (s 161051))) (pair 25524791 pr25524791 (pair 1011185971 pr1011185971 (s
    2197) (s 161051)) (pair 1011185971 pr1011185971 (s 2197) (s 161051)))))))))))))))))) (pair
    1291 pr1291 (pair 907 pr907 (s 27) (pair 21787 pr21787 (s 27) (pair 491 pr491 (pair 67231
    pr67231 (s 27) (pair 751 pr751 (s 27) (pair 125731 pr125731 (s 27) (pair 96911 pr96911 (s
    2197) (pair 2971 pr2971 (s 27) (pair 331 pr331 (s 27) (pair 989955251 pr989955251 (pair 43
    pr43 (s 27) (pair 823 pr823 (s 27) (pair 271 pr271 (s 27) (pair 251 pr251 (pair 691 pr691 (s
    27) (s 161051)) (s 161051))))) (pair 691 pr691 (s 27) (pair 68053211 pr68053211 (pair 7 pr7 z
    z) (pair 1011185971 pr1011185971 (s 2197) (s 161051))))))))))) (pair 191 pr191 (s 2197) (pair
    1871 pr1871 (pair 7 pr7 z z) (pair 71 pr71 (pair 151 pr151 (s 27) (pair 67231 pr67231 (s 27)
    (pair 751 pr751 (s 27) (pair 125731 pr125731 (s 27) (pair 96911 pr96911 (s 2197) (pair 2971
    pr2971 (s 27) (pair 331 pr331 (s 27) (pair 603791 pr603791 (pair 989955251 pr989955251 (pair
    43 pr43 (s 27) (pair 823 pr823 (s 27) (s 161051))) (pair 691 pr691 (s 27) (s 161051))) (pair
    989955251 pr989955251 (pair 43 pr43 (s 27) (pair 823 pr823 (s 27) (s 161051))) (pair 691 pr691
    (s 27) (s 161051))))))))))) (pair 151 pr151 (s 27) (pair 211 pr211 (s 2197) (pair 67231
    pr67231 (s 27) (pair 751 pr751 (s 27) (s 161051))))))))))) (pair 21787 pr21787 (pair 989955251
    pr989955251 (pair 43 pr43 (s 27) (pair 823 pr823 (s 27) (pair 271 pr271 (s 27) (pair 251 pr251
    (pair 691 pr691 (s 27) (s 161051)) (s 161051))))) (pair 691 pr691 (s 27) (pair 751 pr751 (s
    27) (s 161051)))) (pair 491 pr491 (pair 67231 pr67231 (pair 6579439 pr6579439 (s 2197) (pair
    8951 pr8951 (pair 439 pr439 (s 27) (pair 523 pr523 (s 2197) (pair 3491 pr3491 (pair 21472771
    pr21472771 (s 27) (pair 989955251 pr989955251 (pair 43 pr43 (s 27) (pair 823 pr823 (s 27) (s
    161051))) (pair 691 pr691 (s 27) (s 161051)))) (s 161051)))) (pair 71 pr71 (pair 17891 pr17891
    (s 2197) (s 161051)) (s 161051)))) (pair 751 pr751 (pair 7 pr7 z z) (pair 125731 pr125731
    (pair 7 pr7 z z) (pair 96911 pr96911 (s 2197) (pair 2971 pr2971 (pair 19 pr19 (s 27) (pair 151
    pr151 (s 27) (pair 911 pr911 (pair 989955251 pr989955251 (pair 43 pr43 (s 27) (pair 823 pr823
    (s 27) (s 161051))) (pair 691 pr691 (s 27) (s 161051))) (s 161051)))) (pair 331 pr331 (pair 7
    pr7 z z) (pair 989955251 pr989955251 (pair 43 pr43 (pair 631 pr631 (s 27) (s 161051)) (pair
    823 pr823 (pair 7 pr7 z z) (s 161051))) (pair 691 pr691 (pair 19 pr19 (s 27) (pair 151 pr151
    (s 27) (pair 911 pr911 (pair 1011185971 pr1011185971 (s 2197) (s 161051)) (s 161051)))) (s
    161051))))))))) (pair 191 pr191 (s 2197) (pair 1871 pr1871 (pair 7 pr7 z z) (pair 71 pr71
    (pair 151 pr151 (pair 7 pr7 z z) (pair 67231 pr67231 (pair 603791 pr603791 (pair 6579439
    pr6579439 (s 2197) (s 161051)) (pair 6579439 pr6579439 (s 2197) (s 161051))) (pair 751 pr751
    (pair 7 pr7 z z) (s 161051)))) (s 161051)))))))) (pair 1011185971 pr1011185971 (pair 379 pr379
    (s 27) (pair 45869891 pr45869891 (pair 7 pr7 z z) (pair 71 pr71 (pair 1351141711 pr1351141711
    (s 27) (pair 1871 pr1871 (pair 7 pr7 z z) (pair 151 pr151 (s 27) (fork 5 pr5 z z z z)))) (pair
    211 pr211 (s 2197) (pair 1351141711 pr1351141711 (s 27) (pair 1871 pr1871 (pair 7 pr7 z z)
    (pair 151 pr151 (s 27) (fork 5 pr5 z z z z)))))))) (fork 5 pr5 z z z z)))))) (pair 21491
    pr21491 (fork 5 pr5 (pair 31 pr31 z z) z (s 25) z) (pair 31 pr31 (pair 331 pr331 (s 27) (pair
    1011185971 pr1011185971 (s 27) (pair 11 pr11 (pair 7 pr7 z z) (fork 5 pr5 z z z z)))) (pair 11
    pr11 (pair 7 pr7 z z) (pair 17351 pr17351 (pair 1063 pr1063 (pair 21787 pr21787 (s 27) (pair
    491 pr491 (pair 67231 pr67231 (s 27) (pair 751 pr751 (s 27) (pair 125731 pr125731 (s 27) (pair
    96911 pr96911 (s 2197) (pair 2971 pr2971 (s 27) (pair 331 pr331 (s 27) (pair 377011 pr377011
    (s 27) (pair 25524791 pr25524791 (pair 1011185971 pr1011185971 (s 2197) (pair 16020797851
    pr16020797851 (s 27) (s 161051))) (pair 1011185971 pr1011185971 (s 2197) (pair 16020797851
    pr16020797851 (s 27) (s 161051))))))))))) (pair 191 pr191 (s 2197) (pair 1871 pr1871 (pair 7
    pr7 z z) (pair 71 pr71 (pair 151 pr151 (s 27) (pair 67231 pr67231 (s 27) (pair 751 pr751 (s
    27) (pair 125731 pr125731 (s 27) (pair 96911 pr96911 (s 2197) (pair 2971 pr2971 (s 27) (pair
    331 pr331 (s 27) (pair 377011 pr377011 (s 27) (pair 603791 pr603791 (pair 25524791 pr25524791
    (pair 1011185971 pr1011185971 (s 2197) (pair 16020797851 pr16020797851 (s 27) (s 161051)))
    (pair 1011185971 pr1011185971 (s 2197) (pair 16020797851 pr16020797851 (s 27) (s 161051))))
    (pair 25524791 pr25524791 (pair 1011185971 pr1011185971 (s 2197) (pair 16020797851
    pr16020797851 (s 27) (s 161051))) (pair 1011185971 pr1011185971 (s 2197) (pair 16020797851
    pr16020797851 (s 27) (s 161051))))))))))))) (pair 151 pr151 (s 27) (pair 211 pr211 (s 2197)
    (pair 67231 pr67231 (s 27) (pair 751 pr751 (s 27) (pair 125731 pr125731 (s 27) (pair 96911
    pr96911 (s 2197) (pair 2971 pr2971 (s 27) (pair 331 pr331 (s 27) (pair 377011 pr377011 (s 27)
    (pair 603791 pr603791 (pair 25524791 pr25524791 (pair 1011185971 pr1011185971 (s 2197) (s
    161051)) (pair 1011185971 pr1011185971 (s 2197) (s 161051))) (pair 25524791 pr25524791 (pair
    1011185971 pr1011185971 (s 2197) (s 161051)) (pair 1011185971 pr1011185971 (s 2197) (s
    161051)))))))))))))))))) (pair 1291 pr1291 (pair 907 pr907 (s 27) (pair 21787 pr21787 (s 27)
    (pair 491 pr491 (pair 67231 pr67231 (s 27) (pair 751 pr751 (s 27) (pair 125731 pr125731 (s 27)
    (pair 96911 pr96911 (s 2197) (pair 2971 pr2971 (s 27) (pair 331 pr331 (s 27) (pair 989955251
    pr989955251 (pair 43 pr43 (s 27) (pair 823 pr823 (s 27) (pair 271 pr271 (s 27) (pair 251 pr251
    (pair 691 pr691 (s 27) (s 161051)) (s 161051))))) (pair 691 pr691 (s 27) (pair 68053211
    pr68053211 (pair 7 pr7 z z) (pair 1011185971 pr1011185971 (s 2197) (s 161051))))))))))) (pair
    191 pr191 (s 2197) (pair 1871 pr1871 (pair 7 pr7 z z) (pair 71 pr71 (pair 151 pr151 (s 27)
    (pair 67231 pr67231 (s 27) (pair 751 pr751 (s 27) (pair 125731 pr125731 (s 27) (pair 96911
    pr96911 (s 2197) (pair 2971 pr2971 (s 27) (pair 331 pr331 (s 27) (pair 603791 pr603791 (pair
    989955251 pr989955251 (pair 43 pr43 (s 27) (pair 823 pr823 (s 27) (s 161051))) (pair 691 pr691
    (s 27) (s 844596301))) (pair 989955251 pr989955251 (pair 43 pr43 (s 27) (pair 823 pr823 (s 27)
    (s 161051))) (pair 691 pr691 (s 27) (s 161051))))))))))) (pair 151 pr151 (s 27) (pair 211
    pr211 (s 2197) (pair 67231 pr67231 (s 27) (pair 751 pr751 (s 27) (s 161051))))))))))) (pair
    21787 pr21787 (pair 989955251 pr989955251 (pair 43 pr43 (s 27) (pair 823 pr823 (s 27) (pair
    271 pr271 (s 27) (pair 251 pr251 (pair 691 pr691 (s 27) (s 161051)) (s 161051))))) (pair 691
    pr691 (s 27) (pair 751 pr751 (s 27) (s 161051)))) (pair 491 pr491 (pair 67231 pr67231 (pair
    6579439 pr6579439 (s 2197) (pair 8951 pr8951 (pair 439 pr439 (s 27) (pair 523 pr523 (s 2197)
    (pair 3491 pr3491 (pair 21472771 pr21472771 (s 27) (pair 989955251 pr989955251 (pair 43 pr43
    (s 27) (pair 823 pr823 (s 27) (s 161051))) (pair 691 pr691 (s 27) (s 161051)))) (s 161051))))
    (pair 71 pr71 (pair 17891 pr17891 (s 2197) (s 161051)) (s 161051)))) (pair 751 pr751 (pair 7
    pr7 z z) (pair 125731 pr125731 (pair 7 pr7 z z) (pair 96911 pr96911 (s 2197) (pair 2971 pr2971
    (pair 19 pr19 (s 27) (pair 151 pr151 (s 27) (pair 911 pr911 (pair 989955251 pr989955251 (pair
    43 pr43 (s 27) (pair 823 pr823 (s 27) (s 161051))) (pair 691 pr691 (s 27) (s 161051))) (s
    161051)))) (pair 331 pr331 (pair 7 pr7 z z) (pair 989955251 pr989955251 (pair 43 pr43 (pair
    631 pr631 (s 27) (s 161051)) (pair 823 pr823 (pair 7 pr7 z z) (s 161051))) (pair 691 pr691
    (pair 19 pr19 (s 27) (pair 151 pr151 (s 27) (pair 911 pr911 (pair 1011185971 pr1011185971 (s
    2197) (s 161051)) (s 161051)))) (s 161051))))))))) (pair 191 pr191 (s 2197) (pair 1871 pr1871
    (pair 7 pr7 z z) (pair 71 pr71 (pair 151 pr151 (pair 7 pr7 z z) (pair 67231 pr67231 (pair
    603791 pr603791 (pair 6579439 pr6579439 (s 2197) (s 161051)) (pair 6579439 pr6579439 (s 2197)
    (s 161051))) (pair 751 pr751 (pair 7 pr7 z z) (s 161051)))) (s 161051)))))))) (pair 1011185971
    pr1011185971 (pair 379 pr379 (s 27) (pair 45869891 pr45869891 (pair 7 pr7 z z) (pair 71 pr71
    (pair 1351141711 pr1351141711 (s 27) (pair 1871 pr1871 (pair 7 pr7 z z) (pair 151 pr151 (s 27)
    (fork 5 pr5 z z z z)))) (pair 211 pr211 (s 2197) (pair 1351141711 pr1351141711 (s 27) (pair
    1871 pr1871 (pair 7 pr7 z z) (pair 151 pr151 (s 27) (fork 5 pr5 z z z z)))))))) (fork 5 pr5 z
    z z z))))))) (pair 31 pr31 (pair 331 pr331 (s 27) (pair 5 pr5 z z)) (pair 5 pr5 z z)) (pair 7
    pr7 (s 27) (pair 31 pr31 (s 27) (pair 5 pr5 z z)))) (fork 30941 pr30941 (pair 14083 pr14083
    (pair 4591 pr4591 (pair 127 pr127 (s 27) (fork 157 pr157 (s 27) (pair 11 pr11 (pair 7 pr7 z z)
    (pair 31 pr31 (s 27) (pair 17351 pr17351 (pair 1063 pr1063 (s 27) (pair 1291 pr1291 (s 27)
    (pair 21787 pr21787 (s 27) (pair 491 pr491 (pair 67231 pr67231 (s 27) (pair 751 pr751 (s 27)
    (s 161051))) (pair 191 pr191 (pair 7 pr7 z z) (s 161051)))))) (fork 5 pr5 z z z z)))) (pair 79
    pr79 (s 27) (pair 433 pr433 (s 27) (pair 11 pr11 (pair 7 pr7 z z) (pair 5 pr5 z z)))) (s 27)))
    (pair 11 pr11 (pair 7 pr7 z z) (pair 8079064749671 pr8079064749671 (pair 1097805557839
    pr1097805557839 (pair 7 pr7 z z) (pair 3391 pr3391 (pair 3834091 pr3834091 (s 27) (fork 5 pr5
    z z z z)) (pair 71 pr71 (pair 128291 pr128291 (pair 7 pr7 z z) (pair 571 pr571 (pair 7 pr7 z
    z) (pair 1531 pr1531 (pair 19 pr19 (s 27) (pair 151 pr151 (s 27) (pair 911 pr911 (pair 1831
    pr1831 (s 27) (s 161051)) (s 161051)))) (pair 691 pr691 (pair 19 pr19 (s 27) (pair 151 pr151
    (s 27) (pair 911 pr911 (pair 1831 pr1831 (s 27) (s 161051)) (s 161051)))) (s 161051))))) (pair
    211 pr211 (pair 31 pr31 (s 27) (s 161051)) (pair 128291 pr128291 (pair 7 pr7 z z) (s
    161051)))))) (fork 5 pr5 z z z z)))) (pair 11 pr11 (pair 7 pr7 z z) (pair 71 pr71 (fork 5 pr5
    z z z z) (pair 211 pr211 (pair 31 pr31 (pair 331 pr331 (s 27) (fork 5 pr5 z z z z)) (pair
    17351 pr17351 (pair 1063 pr1063 (pair 21787 pr21787 (s 27) (pair 491 pr491 (pair 67231 pr67231
    (s 27) (pair 751 pr751 (s 27) (pair 125731 pr125731 (s 27) (pair 96911 pr96911 (pair 19 pr19
    (s 27) (pair 67 pr67 (s 27) (pair 151 pr151 (s 27) (pair 911 pr911 (pair 18307 pr18307 (s
    371293) (s 161051)) (s 161051))))) (pair 2971 pr2971 (s 27) (pair 131 pr131 (pair 331 pr331 (s
    27) (pair 377011 pr377011 (s 27) (pair 25524791 pr25524791 (pair 16020797851 pr16020797851 (s
    27) (s 161051)) (pair 16020797851 pr16020797851 (s 27) (s 161051))))) (pair 331 pr331 (s 27)
    (pair 377011 pr377011 (s 27) (pair 25524791 pr25524791 (pair 16020797851 pr16020797851 (s 27)
    (s 161051)) (pair 16020797851 pr16020797851 (s 27) (s 161051))))))))))) (pair 191 pr191 (s
    371293) (pair 1871 pr1871 (pair 7 pr7 z z) (pair 151 pr151 (s 27) (pair 67231 pr67231 (s 27)
    (pair 751 pr751 (s 27) (s 161051)))))))) (pair 1291 pr1291 (pair 907 pr907 (s 27) (pair 21787
    pr21787 (s 27) (pair 491 pr491 (pair 67231 pr67231 (s 27) (pair 751 pr751 (s 27) (s 161051)))
    (pair 191 pr191 (s 371293) (s 161051))))) (s 161051))) (fork 5 pr5 z z z z))) (fork 5 pr5 z z
    z z))))) (pair 11 pr11 (pair 7 pr7 z z) (pair 69617111 pr69617111 (pair 7 pr7 z z) (pair 31
    pr31 (pair 331 pr331 (pair 7 pr7 z z) (fork 5 pr5 z z z z)) (pair 17351 pr17351 (pair 1063
    pr1063 (pair 21787 pr21787 (pair 377011 pr377011 (s 27) (pair 25524791 pr25524791 (pair
    16020797851 pr16020797851 (s 27) (s 161051)) (pair 16020797851 pr16020797851 (s 27) (s
    161051)))) (pair 491 pr491 (pair 67231 pr67231 (pair 377011 pr377011 (s 27) (pair 6579439
    pr6579439 (s 27) (s 161051))) (pair 751 pr751 (pair 7 pr7 z z) (s 161051))) (pair 191 pr191
    (pair 7 pr7 z z) (s 161051)))) (pair 1291 pr1291 (pair 907 pr907 (pair 7 pr7 z z) (s 161051))
    (s 161051))) (s 161051))))) (s 27) (s 27)) (pair 7 pr7 (pair 19 pr19 (pair 127 pr127 (s 27)
    (pair 262209281 pr262209281 (s 169) (pair 5 pr5 z z))) (pair 151 pr151 (pair 911 pr911 (pair
    1093 pr1093 (s 27) (pair 11 pr11 z z)) (pair 5 pr5 z z)) (pair 5 pr5 z z))) (pair 2801 pr2801
    (pair 37 pr37 (pair 43 pr43 (pair 67 pr67 (s 27) (pair 631 pr631 (s 27) (pair 5 pr5 z z)))
    (pair 67 pr67 (pair 31 pr31 z z) (pair 761 pr761 (pair 4933 pr4933 (pair 127 pr127 (s 27)
    (pair 193 pr193 (s 27) (pair 331 pr331 (s 27) (pair 5 pr5 z z)))) (pair 11 pr11 z z)) (pair 5
    pr5 z z)))) (pair 11 pr11 z z)) (pair 5 pr5 z z))) (pair 7 pr7 (pair 19 pr19 (s 27) (pair 61
    pr61 (s 27) (pair 5 pr5 z z))) (pair 61 pr61 (pair 97 pr97 (s 27) (pair 11 pr11 z z)) (pair 5
    pr5 z z)))) (pair 11 pr11 (pair 7 pr7 (pair 19 pr19 z z) (pair 19 pr19 z z)) (fork 5 pr5 z z
    (pair 3221 pr3221 (pair 10378063 pr10378063 (pair 769 pr769 (pair 31 pr31 z z) (pair 541 pr541
    (pair 7 pr7 z z) (s 25))) (pair 33151 pr33151 (pair 366340651 pr366340651 (pair 3229 pr3229
    (pair 7 pr7 z z) (pair 202519 pr202519 (pair 7 pr7 z z) (pair 11827061 pr11827061 (pair 397
    pr397 (pair 31 pr31 z z) (pair 523 pr523 (pair 13 pr13 z z) (pair 3491 pr3491 (pair 12190573
    pr12190573 (pair 21472771 pr21472771 (s 243) (s 25)) (pair 181 pr181 (pair 79 pr79 z z) (s
    161051))) (s 161051)))) (s 161051)))) (s 25)) (s 25))) (s 25)) z))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude5 : Excluded 5 :=
  exclude 5 (fork 5 pr5 (pair 31 pr31 (s 3) (pair 11 pr11 (pair 7 pr7 (s 3) (pair 19 pr19 (s 3)
    (pair 151 pr151 (s 3) (pair 911 pr911 (fork 2801 pr2801 (pair 43 pr43 (s 3) (fork 37 pr37 (s
    3) (fork 41 pr41 (pair 1723 pr1723 (s 3) (pair 4271 pr4271 (pair 199 pr199 (s 3) (pair 331
    pr331 (s 3) (s 125))) (s 125))) (s 125) (s 3) (s 3)) (pair 4933 pr4933 (s 3) (pair 830833
    pr830833 (s 3) (s 1331))) (s 3))) (s 125) (s 3) (s 3)) (s 125))))) (fork 3221 pr3221 (pair
    10378063 pr10378063 (s 3) (pair 33151 pr33151 (s 3) (s 125))) (s 125) (s 3) (s 3)))) (pair 11
    pr11 (pair 7 pr7 (s 3) (pair 19 pr19 (s 3) (pair 151 pr151 (s 3) (pair 71 pr71 (pair 911 pr911
    (fork 2801 pr2801 (pair 43 pr43 (s 3) (fork 37 pr37 (s 3) (fork 41 pr41 (pair 1723 pr1723 (s
    3) (pair 4271 pr4271 (pair 199 pr199 (s 3) (pair 331 pr331 (s 3) (pair 22199431 pr22199431 (s
    3) (fork 277 pr277 (s 3) (fork 4933 pr4933 (s 3) (s 1331) (pair 2467 pr2467 (s 3) (s 1331)) (s
    3)) (pair 139 pr139 (s 3) (pair 4933 pr4933 (s 3) (s 1331))) (s 3))))) (s 1331))) (pair 4271
    pr4271 (pair 199 pr199 (s 3) (pair 331 pr331 (s 3) (pair 22199431 pr22199431 (s 3) (fork 277
    pr277 (s 3) (fork 4933 pr4933 (s 3) (s 1331) (pair 2467 pr2467 (s 3) (s 1331)) (s 3)) (pair
    139 pr139 (s 3) (pair 4933 pr4933 (s 3) (s 1331))) (s 3))))) (s 1331)) (s 3) (s 3)) (pair 4933
    pr4933 (s 3) (pair 31 pr31 (s 3) (s 1331))) (s 3))) (pair 6294091 pr6294091 (s 3) (pair
    1963111 pr1963111 (s 3) (fork 61 pr61 (s 3) (s 3125) (pair 31 pr31 (s 3) (s 3125)) (s 3)))) (s
    3) (s 3)) (fork 701 pr701 (pair 492103 pr492103 (s 3) (fork 2801 pr2801 (pair 43 pr43 (s 3)
    (fork 37 pr37 (s 3) (s 1331) (pair 4933 pr4933 (s 3) (s 1331)) (s 3))) (pair 6294091 pr6294091
    (s 3) (pair 1963111 pr1963111 (s 3) (s 3125))) (s 3) (s 3))) (fork 101 pr101 (pair 10303
    pr10303 (s 3) (fork 2801 pr2801 (pair 43 pr43 (s 3) (fork 37 pr37 (s 3) (s 1331) (pair 4933
    pr4933 (s 3) (s 1331)) (s 3))) (pair 6294091 pr6294091 (s 3) (s 3125)) (s 3) (s 3))) (pair 31
    pr31 (s 3) (s 1331)) (s 3) (s 3)) (s 3) (s 3))) (pair 211 pr211 (s 3) (pair 911 pr911 (fork
    1361 pr1361 (pair 142591 pr142591 (s 3) (s 1331)) (pair 58044391 pr58044391 (s 3) (s 1331)) (s
    3) (s 3)) (s 1331))))))) (pair 71 pr71 (fork 3221 pr3221 (pair 10378063 pr10378063 (s 3) (pair
    33151 pr33151 (s 3) (fork 5113 pr5113 (s 3) (pair 4751 pr4751 (fork 22576753 pr22576753 (s 3)
    (pair 169691 pr169691 (pair 7 pr7 (s 3) (pair 127 pr127 (s 3) (pair 151 pr151 (s 3) (pair
    214507 pr214507 (s 3) (fork 101 pr101 (pair 10303 pr10303 (s 3) (fork 2621 pr2621 (pair 103
    pr103 (s 3) (pair 10332211 pr10332211 (s 3) (pair 31 pr31 (s 3) (s 161051)))) (pair 102451
    pr102451 (s 3) (s 3125)) (s 3) (s 3))) (pair 31 pr31 (s 3) (s 3125)) (s 3) (s 3)))))) (fork
    13080080081 pr13080080081 (pair 619 pr619 (s 3) (s 161051)) (pair 31 pr31 (s 3) (s 161051)) (s
    3) (s 3))) (pair 193 pr193 (s 3) (pair 23 pr23 (pair 7 pr7 (s 3) (pair 79 pr79 (s 3) (pair
    2543 pr2543 (pair 43 pr43 (s 3) (pair 21493 pr21493 (s 3) (pair 181 pr181 (s 3) (pair
    7671019621 pr7671019621 (s 3) (pair 2801 pr2801 (pair 37 pr37 (s 3) (s 161051)) (s 3125))))))
    (pair 2801 pr2801 (pair 37 pr37 (s 3) (pair 43 pr43 (s 3) (pair 4933 pr4933 (s 3) (s
    161051)))) (pair 6294091 pr6294091 (s 3) (pair 1963111 pr1963111 (s 3) (s 3125))))))) (pair
    292561 pr292561 (s 3) (pair 2543 pr2543 (pair 7 pr7 (s 3) (pair 43 pr43 (s 3) (pair 21493
    pr21493 (s 3) (pair 181 pr181 (s 3) (s 161051))))) (pair 7151 pr7151 (pair 7 pr7 (s 3) (pair
    19 pr19 (s 3) (pair 37 pr37 (s 3) (s 161051)))) (pair 211 pr211 (s 3) (s 3125))))))) (s 3))
    (pair 31 pr31 (s 3) (pair 17351 pr17351 (pair 1063 pr1063 (s 3) (pair 1291 pr1291 (s 3) (s
    161051))) (s 161051)))) (pair 2557 pr2557 (s 3) (pair 12011 pr12011 (pair 1459 pr1459 (s 3)
    (pair 31 pr31 (s 3) (pair 98887 pr98887 (s 3) (pair 17351 pr17351 (pair 13 pr13 (s 3) (pair
    1063 pr1063 (s 3) (pair 1291 pr1291 (s 3) (s 161051)))) (s 161051))))) (pair 459186991
    pr459186991 (s 3) (pair 9065531 pr9065531 (pair 67 pr67 (s 3) (pair 26881 pr26881 (s 3) (s
    3125))) (s 3125))))) (s 3)))) (pair 1957650063931 pr1957650063931 (s 3) (fork 41 pr41 (pair
    1723 pr1723 (s 3) (fork 5113 pr5113 (s 3) (pair 4751 pr4751 (fork 6101 pr6101 (pair 7 pr7 (s
    3) (pair 31 pr31 (s 3) (pair 171559 pr171559 (s 3) (s 161051)))) (fork 22576753 pr22576753 (s
    3) (pair 169691 pr169691 (pair 7 pr7 (s 3) (pair 127 pr127 (s 3) (pair 151 pr151 (s 3) (s
    3125)))) (s 3125)) (pair 193 pr193 (s 3) (pair 1445413861 pr1445413861 (s 3) (s 3125))) (s 3))
    (s 3) (s 3)) (pair 31 pr31 (s 3) (s 3125))) (pair 2557 pr2557 (s 3) (pair 1445413861
    pr1445413861 (s 3) (pair 6101 pr6101 (pair 7 pr7 (s 3) (pair 31 pr31 (s 3) (s 3125))) (s
    3125)))) (s 3))) (fork 5113 pr5113 (s 3) (pair 4751 pr4751 (fork 579281 pr579281 (pair 331
    pr331 (s 3) (s 3125)) (s 3125) (s 3) (s 3)) (s 3125)) (pair 2557 pr2557 (s 3) (pair 12011
    pr12011 (pair 1459 pr1459 (s 3) (pair 31 pr31 (s 3) (s 3125))) (s 3125))) (s 3)) (s 3) (s 3)))
    (s 3) (s 3)) (pair 211 pr211 (s 3) (fork 1361 pr1361 (pair 142591 pr142591 (s 3) (fork 13 pr13
    (s 3) (fork 61 pr61 (s 3) (s 3125) (pair 31 pr31 (s 3) (s 3125)) (s 3)) (pair 7 pr7 (s 3)
    (pair 61 pr61 (s 169) (s 3125))) (s 3))) (pair 58044391 pr58044391 (s 3) (s 3125)) (s 3) (s
    3))))) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude7 : Excluded 7 :=
  exclude 7 (pair 7 pr7 (s 3) (fork 2801 pr2801 (pair 43 pr43 (s 3) (fork 3500201 pr3500201 (pair
    28411 pr28411 (s 3) (s 5)) (s 5) (s 3) (s 3))) (s 5) (s 3) (s 3))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude11 : Excluded 11 :=
  exclude 11 (pair 11 pr11 (s 7) (s 5)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude13 : Excluded 13 :=
  exclude 13 (fork 13 pr13 (s 3) (fork 30941 pr30941 (fork 433 pr433 (s 3) (s 11) (s 7) (s 3)) (s
    5) (s 3) (s 3)) (s 7) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude17 : Excluded 17 :=
  exclude 17 (fork 17 pr17 (pair 307 pr307 (s 3) (pair 1051 pr1051 (s 3) (s 5))) (fork 88741
    pr88741 (s 3) (s 5) (pair 44371 pr44371 (s 3) (s 5)) (s 3)) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude19 : Excluded 19 :=
  exclude 19 (pair 19 pr19 (s 3) (pair 151 pr151 (s 3) (s 5))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude23 : Excluded 23 :=
  exclude 23 (pair 23 pr23 (s 7) (fork 292561 pr292561 (s 3) (s 5) (s 19) (s 3))) (by
    decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude29 : Excluded 29 :=
  exclude 29 (fork 29 pr29 (s 13) (fork 732541 pr732541 (s 3) (s 5) (pair 7793 pr7793 (s 7) (s
    11)) (s 3)) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude31 : Excluded 31 :=
  exclude 31 (pair 31 pr31 (s 3) (s 5)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude37 : Excluded 37 :=
  exclude 37 (fork 37 pr37 (s 3) (s 11) (s 19) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude41 : Excluded 41 :=
  exclude 41 (fork 41 pr41 (pair 1723 pr1723 (s 3) (fork 6101 pr6101 (s 7) (s 5) (s 3) (s 3))) (s
    5) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude43 : Excluded 43 :=
  exclude 43 (pair 43 pr43 (s 3) (fork 3500201 pr3500201 (s 13) (s 5) (s 3) (s 3))) (by
    decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude47 : Excluded 47 :=
  exclude 47 (pair 47 pr47 (s 37) (s 11)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude53 : Excluded 53 :=
  exclude 53 (fork 53 pr53 (s 7) (s 11) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude59 : Excluded 59 :=
  exclude 59 (pair 59 pr59 (fork 3541 pr3541 (s 3) (s 5) (s 7) (s 3)) (s 11)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude61 : Excluded 61 :=
  exclude 61 (fork 61 pr61 (s 3) (s 5) (s 31) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude67 : Excluded 67 :=
  exclude 67 (pair 67 pr67 (s 3) (fork 761 pr761 (fork 26881 pr26881 (s 3) (s 5) (pair 13441
    pr13441 (s 3) (s 5)) (s 3)) (s 5) (s 3) (s 3))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude71 : Excluded 71 :=
  exclude 71 (pair 71 pr71 (fork 5113 pr5113 (s 3) (s 11) (pair 2557 pr2557 (s 3) (s 11)) (s 3))
    (s 5)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude73 : Excluded 73 :=
  exclude 73 (fork 73 pr73 (s 3) (fork 28792661 pr28792661 (s 7) (s 5) (s 3) (s 3)) (s 37) (s 3))
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude79 : Excluded 79 :=
  exclude 79 (pair 79 pr79 (s 3) (fork 39449441 pr39449441 (s 19) (s 5) (s 3) (s 3))) (by
    decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude83 : Excluded 83 :=
  exclude 83 (pair 83 pr83 (s 19) (fork 48037081 pr48037081 (s 3) (s 5) (pair 10037 pr10037 (s 37)
    (s 11)) (s 3))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude89 : Excluded 89 :=
  exclude 89 (fork 89 pr89 (pair 8011 pr8011 (s 3) (s 5)) (pair 691 pr691 (s 3) (s 5)) (s 3) (s
    3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude97 : Excluded 97 :=
  exclude 97 (fork 97 pr97 (s 3) (s 11) (s 7) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude101 : Excluded 101 :=
  exclude 101 (fork 101 pr101 (pair 10303 pr10303 (s 3) (fork 30241 pr30241 (s 3) (s 5) (pair
    15121 pr15121 (s 3) (s 5)) (s 3))) (s 5) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude103 : Excluded 103 :=
  exclude 103 (pair 103 pr103 (s 3) (s 11)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude107 : Excluded 107 :=
  exclude 107 (pair 107 pr107 (s 7) (pair 211 pr211 (s 3) (s 5))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude109 : Excluded 109 :=
  exclude 109 (fork 109 pr109 (s 3) (s 31) (s 5) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude113 : Excluded 113 :=
  exclude 113 (fork 113 pr113 (s 13) (s 11) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude127 : Excluded 127 :=
  exclude 127 (pair 127 pr127 (s 3) (fork 262209281 pr262209281 (s 13) (s 5) (s 3) (s 3))) (by
    decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude131 : Excluded 131 :=
  exclude 131 (pair 131 pr131 (fork 17293 pr17293 (s 3) (fork 384481 pr384481 (s 3) (s 5) (s 7) (s
    3)) (pair 8647 pr8647 (s 3) (s 41)) (s 3)) (s 5)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude137 : Excluded 137 :=
  exclude 137 (fork 137 pr137 (s 7) (s 11) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude139 : Excluded 139 :=
  exclude 139 (pair 139 pr139 (s 3) (s 41)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude149 : Excluded 149 :=
  exclude 149 (fork 149 pr149 (s 7) (pair 251 pr251 (s 43) (s 5)) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude151 : Excluded 151 :=
  exclude 151 (pair 151 pr151 (s 3) (s 5)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude157 : Excluded 157 :=
  exclude 157 (fork 157 pr157 (s 3) (s 11) (s 79) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude163 : Excluded 163 :=
  exclude 163 (pair 163 pr163 (s 3) (s 11)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude167 : Excluded 167 :=
  exclude 167 (pair 167 pr167 (fork 28057 pr28057 (s 3) (s 31) (pair 14029 pr14029 (s 3) (s 11))
    (s 3)) (s 71)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude173 : Excluded 173 :=
  exclude 173 (fork 173 pr173 (pair 30103 pr30103 (s 3) (s 31)) (pair 9431 pr9431 (s 7) (s 5)) (s
    3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude179 : Excluded 179 :=
  exclude 179 (pair 179 pr179 (s 7) (s 11)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude181 : Excluded 181 :=
  exclude 181 (fork 181 pr181 (s 3) (s 5) (s 7) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude191 : Excluded 191 :=
  exclude 191 (pair 191 pr191 (s 7) (s 5)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude193 : Excluded 193 :=
  exclude 193 (fork 193 pr193 (s 3) (fork 1394714501 pr1394714501 (s 19) (s 5) (s 3) (s 3)) (s 97)
    (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude197 : Excluded 197 :=
  exclude 197 (fork 197 pr197 (s 19) (pair 991 pr991 (s 3) (s 5)) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude199 : Excluded 199 :=
  exclude 199 (pair 199 pr199 (s 3) (s 71)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude211 : Excluded 211 :=
  exclude 211 (pair 211 pr211 (s 3) (s 5)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude223 : Excluded 223 :=
  exclude 223 (pair 223 pr223 (s 3) (s 11)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude227 : Excluded 227 :=
  exclude 227 (pair 227 pr227 (s 73) (fork 2666986681 pr2666986681 (s 3) (s 5) (s 29) (s 3))) (by
    decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude229 : Excluded 229 :=
  exclude 229 (fork 229 pr229 (s 3) (s 11) (s 5) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude233 : Excluded 233 :=
  exclude 233 (fork 233 pr233 (s 7) (s 31) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude239 : Excluded 239 :=
  exclude 239 (pair 239 pr239 (s 19) (fork 3276517921 pr3276517921 (s 3) (s 5) (pair 1638258961
    pr1638258961 (s 3) (s 5)) (s 3))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude241 : Excluded 241 :=
  exclude 241 (fork 241 pr241 (s 3) (s 5) (s 11) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude251 : Excluded 251 :=
  exclude 251 (pair 251 pr251 (s 43) (s 5)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude257 : Excluded 257 :=
  exclude 257 (fork 257 pr257 (s 61) (s 11) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude263 : Excluded 263 :=
  exclude 263 (pair 263 pr263 (s 7) (fork 4802611441 pr4802611441 (s 3) (s 5) (pair 379 pr379 (s
    3) (s 11)) (s 3))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude269 : Excluded 269 :=
  exclude 269 (fork 269 pr269 (s 13) (s 11) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude271 : Excluded 271 :=
  exclude 271 (pair 271 pr271 (s 3) (s 5)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude277 : Excluded 277 :=
  exclude 277 (fork 277 pr277 (s 3) (fork 5908670381 pr5908670381 (s 13) (s 5) (s 3) (s 3)) (s
    139) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude281 : Excluded 281 :=
  exclude 281 (fork 281 pr281 (s 109) (s 5) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude283 : Excluded 283 :=
  exclude 283 (pair 283 pr283 (s 3) (s 31)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude293 : Excluded 293 :=
  exclude 293 (fork 293 pr293 (pair 86143 pr86143 (s 3) (s 211)) (pair 17911 pr17911 (s 3) (s 5))
    (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude307 : Excluded 307 :=
  exclude 307 (pair 307 pr307 (s 3) (pair 1051 pr1051 (s 3) (s 5))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude311 : Excluded 311 :=
  exclude 311 (pair 311 pr311 (s 19) (s 5)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude313 : Excluded 313 :=
  exclude 313 (fork 313 pr313 (s 3) (s 11) (s 157) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude317 : Excluded 317 :=
  exclude 317 (fork 317 pr317 (s 7) (s 11) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude331 : Excluded 331 :=
  exclude 331 (pair 331 pr331 (s 3) (s 5)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude337 : Excluded 337 :=
  exclude 337 (fork 337 pr337 (s 3) (fork 12936304421 pr12936304421 (fork 113233 pr113233 (s 3)
    (fork 1421801 pr1421801 (s 43) (s 5) (s 3) (s 3)) (s 11) (s 3)) (s 5) (s 3) (s 3)) (s 13) (s
    3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude347 : Excluded 347 :=
  exclude 347 (pair 347 pr347 (s 7) (s 311)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude349 : Excluded 349 :=
  exclude 349 (fork 349 pr349 (s 3) (s 31) (s 5) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude353 : Excluded 353 :=
  exclude 353 (fork 353 pr353 (s 19) (fork 4201 pr4201 (s 3) (s 5) (s 11) (s 3)) (s 3) (s 3)) (by
    decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude359 : Excluded 359 :=
  exclude 359 (pair 359 pr359 (s 7) (fork 16656709681 pr16656709681 (s 3) (s 5) (pair 371951
    pr371951 (s 19) (s 5)) (s 3))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude367 : Excluded 367 :=
  exclude 367 (pair 367 pr367 (s 3) (s 11)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude373 : Excluded 373 :=
  exclude 373 (fork 373 pr373 (s 3) (fork 19408913261 pr19408913261 (s 19) (s 5) (s 3) (s 3)) (s
    11) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude379 : Excluded 379 :=
  exclude 379 (pair 379 pr379 (s 3) (s 11)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude383 : Excluded 383 :=
  exclude 383 (pair 383 pr383 (fork 147073 pr147073 (s 3) (s 11) (s 151) (s 3)) (s 11)) (by
    decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude389 : Excluded 389 :=
  exclude 389 (fork 389 pr389 (s 7) (s 11) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude397 : Excluded 397 :=
  exclude 397 (fork 397 pr397 (s 3) (fork 24903325661 pr24903325661 (s 7) (s 5) (s 3) (s 3)) (s
    199) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude401 : Excluded 401 :=
  exclude 401 (fork 401 pr401 (s 7) (s 5) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude409 : Excluded 409 :=
  exclude 409 (fork 409 pr409 (s 3) (s 71) (s 5) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude419 : Excluded 419 :=
  exclude 419 (pair 419 pr419 (s 13) (s 31)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude421 : Excluded 421 :=
  exclude 421 (fork 421 pr421 (s 3) (s 5) (s 211) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude431 : Excluded 431 :=
  exclude 431 (pair 431 pr431 (s 7) (s 5)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude433 : Excluded 433 :=
  exclude 433 (fork 433 pr433 (s 3) (s 11) (s 7) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude439 : Excluded 439 :=
  exclude 439 (pair 439 pr439 (s 3) (fork 37226181521 pr37226181521 (s 7) (s 5) (s 3) (s 3))) (by
    decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude443 : Excluded 443 :=
  exclude 443 (pair 443 pr443 (s 7) (s 11)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude449 : Excluded 449 :=
  exclude 449 (fork 449 pr449 (s 97) (s 11) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude457 : Excluded 457 :=
  exclude 457 (fork 457 pr457 (s 3) (fork 43713558101 pr43713558101 (s 433) (s 5) (s 3) (s 3)) (s
    229) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude461 : Excluded 461 :=
  exclude 461 (fork 461 pr461 (s 373) (s 5) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude463 : Excluded 463 :=
  exclude 463 (pair 463 pr463 (s 3) (fork 881 pr881 (s 19) (s 5) (s 3) (s 3))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude467 : Excluded 467 :=
  exclude 467 (pair 467 pr467 (s 19) (s 11)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude479 : Excluded 479 :=
  exclude 479 (pair 479 pr479 (s 43) (fork 52753304641 pr52753304641 (s 3) (s 5) (s 19) (s 3)))
    (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude487 : Excluded 487 :=
  exclude 487 (pair 487 pr487 (s 3) (s 11)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude491 : Excluded 491 :=
  exclude 491 (pair 491 pr491 (s 37) (s 5)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude499 : Excluded 499 :=
  exclude 499 (pair 499 pr499 (s 3) (s 11)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude503 : Excluded 503 :=
  exclude 503 (pair 503 pr503 (s 13) (fork 64141071121 pr64141071121 (s 3) (s 5) (pair 1033 pr1033
    (s 3) (pair 601 pr601 (s 3) (s 5))) (s 3))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude509 : Excluded 509 :=
  exclude 509 (fork 509 pr509 (s 43) (s 11) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude521 : Excluded 521 :=
  exclude 521 (fork 521 pr521 (s 31) (s 5) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude523 : Excluded 523 :=
  exclude 523 (pair 523 pr523 (s 3) (pair 21472771 pr21472771 (s 3) (s 5))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude541 : Excluded 541 :=
  exclude 541 (fork 541 pr541 (s 3) (s 5) (s 271) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude547 : Excluded 547 :=
  exclude 547 (pair 547 pr547 (s 3) (s 431)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude557 : Excluded 557 :=
  exclude 557 (fork 557 pr557 (s 7) (fork 96427561501 pr96427561501 (s 3) (s 5) (s 23) (s 3)) (s
    3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude563 : Excluded 563 :=
  exclude 563 (pair 563 pr563 (s 31) (fork 100648118041 pr100648118041 (s 3) (s 5) (pair 769 pr769
    (s 3) (s 541)) (s 3))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude569 : Excluded 569 :=
  exclude 569 (fork 569 pr569 (s 7) (s 61) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude571 : Excluded 571 :=
  exclude 571 (pair 571 pr571 (s 3) (s 5)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude577 : Excluded 577 :=
  exclude 577 (fork 577 pr577 (s 3) (s 11) (s 17) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude587 : Excluded 587 :=
  exclude 587 (pair 587 pr587 (s 547) (s 11)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude593 : Excluded 593 :=
  exclude 593 (fork 593 pr593 (s 163) (s 31) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude599 : Excluded 599 :=
  exclude 599 (pair 599 pr599 (s 7) (s 11)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude601 : Excluded 601 :=
  exclude 601 (fork 601 pr601 (s 3) (s 5) (s 7) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude607 : Excluded 607 :=
  exclude 607 (pair 607 pr607 (s 3) (s 61)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude613 : Excluded 613 :=
  exclude 613 (fork 613 pr613 (s 3) (s 131) (s 307) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude617 : Excluded 617 :=
  exclude 617 (fork 617 pr617 (s 97) (fork 145159381141 pr145159381141 (s 3) (s 5) (s 17) (s 3))
    (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude619 : Excluded 619 :=
  exclude 619 (pair 619 pr619 (s 3) (s 11)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude631 : Excluded 631 :=
  exclude 631 (pair 631 pr631 (s 3) (s 5)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude641 : Excluded 641 :=
  exclude 641 (fork 641 pr641 (s 7) (s 5) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude643 : Excluded 643 :=
  exclude 643 (pair 643 pr643 (s 3) (s 11)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude647 : Excluded 647 :=
  exclude 647 (pair 647 pr647 (s 211) (s 11)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude653 : Excluded 653 :=
  exclude 653 (fork 653 pr653 (s 7) (s 11) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude659 : Excluded 659 :=
  exclude 659 (pair 659 pr659 (s 13) (s 31)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude661 : Excluded 661 :=
  exclude 661 (fork 661 pr661 (s 3) (s 5) (s 331) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude673 : Excluded 673 :=
  exclude 673 (fork 673 pr673 (s 3) (s 421) (s 337) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude677 : Excluded 677 :=
  exclude 677 (fork 677 pr677 (pair 459007 pr459007 (s 3) (fork 1061 pr1061 (s 7) (s 5) (s 3) (s
    3))) (s 571) (s 3) (s 3)) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude683 : Excluded 683 :=
  exclude 683 (pair 683 pr683 (s 7) (pair 1151 pr1151 (s 19) (s 5))) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma exclude691 : Excluded 691 :=
  exclude 691 (pair 691 pr691 (s 3) (s 5)) (by decide +kernel)

private def exclusions : List {b : ℕ // Excluded b} :=
  [⟨3, exclude3⟩, ⟨5, exclude5⟩, ⟨7, exclude7⟩, ⟨11, exclude11⟩, ⟨13, exclude13⟩, ⟨17, exclude17⟩,
    ⟨19, exclude19⟩, ⟨23, exclude23⟩, ⟨29, exclude29⟩, ⟨31, exclude31⟩, ⟨37, exclude37⟩, ⟨41,
    exclude41⟩, ⟨43, exclude43⟩, ⟨47, exclude47⟩, ⟨53, exclude53⟩, ⟨59, exclude59⟩, ⟨61,
    exclude61⟩, ⟨67, exclude67⟩, ⟨71, exclude71⟩, ⟨73, exclude73⟩, ⟨79, exclude79⟩, ⟨83,
    exclude83⟩, ⟨89, exclude89⟩, ⟨97, exclude97⟩, ⟨101, exclude101⟩, ⟨103, exclude103⟩, ⟨107,
    exclude107⟩, ⟨109, exclude109⟩, ⟨113, exclude113⟩, ⟨127, exclude127⟩, ⟨131, exclude131⟩, ⟨137,
    exclude137⟩, ⟨139, exclude139⟩, ⟨149, exclude149⟩, ⟨151, exclude151⟩, ⟨157, exclude157⟩, ⟨163,
    exclude163⟩, ⟨167, exclude167⟩, ⟨173, exclude173⟩, ⟨179, exclude179⟩, ⟨181, exclude181⟩, ⟨191,
    exclude191⟩, ⟨193, exclude193⟩, ⟨197, exclude197⟩, ⟨199, exclude199⟩, ⟨211, exclude211⟩, ⟨223,
    exclude223⟩, ⟨227, exclude227⟩, ⟨229, exclude229⟩, ⟨233, exclude233⟩, ⟨239, exclude239⟩, ⟨241,
    exclude241⟩, ⟨251, exclude251⟩, ⟨257, exclude257⟩, ⟨263, exclude263⟩, ⟨269, exclude269⟩, ⟨271,
    exclude271⟩, ⟨277, exclude277⟩, ⟨281, exclude281⟩, ⟨283, exclude283⟩, ⟨293, exclude293⟩, ⟨307,
    exclude307⟩, ⟨311, exclude311⟩, ⟨313, exclude313⟩, ⟨317, exclude317⟩, ⟨331, exclude331⟩, ⟨337,
    exclude337⟩, ⟨347, exclude347⟩, ⟨349, exclude349⟩, ⟨353, exclude353⟩, ⟨359, exclude359⟩, ⟨367,
    exclude367⟩, ⟨373, exclude373⟩, ⟨379, exclude379⟩, ⟨383, exclude383⟩, ⟨389, exclude389⟩, ⟨397,
    exclude397⟩, ⟨401, exclude401⟩, ⟨409, exclude409⟩, ⟨419, exclude419⟩, ⟨421, exclude421⟩, ⟨431,
    exclude431⟩, ⟨433, exclude433⟩, ⟨439, exclude439⟩, ⟨443, exclude443⟩, ⟨449, exclude449⟩, ⟨457,
    exclude457⟩, ⟨461, exclude461⟩, ⟨463, exclude463⟩, ⟨467, exclude467⟩, ⟨479, exclude479⟩, ⟨487,
    exclude487⟩, ⟨491, exclude491⟩, ⟨499, exclude499⟩, ⟨503, exclude503⟩, ⟨509, exclude509⟩, ⟨521,
    exclude521⟩, ⟨523, exclude523⟩, ⟨541, exclude541⟩, ⟨547, exclude547⟩, ⟨557, exclude557⟩, ⟨563,
    exclude563⟩, ⟨569, exclude569⟩, ⟨571, exclude571⟩, ⟨577, exclude577⟩, ⟨587, exclude587⟩, ⟨593,
    exclude593⟩, ⟨599, exclude599⟩, ⟨601, exclude601⟩, ⟨607, exclude607⟩, ⟨613, exclude613⟩, ⟨617,
    exclude617⟩, ⟨619, exclude619⟩, ⟨631, exclude631⟩, ⟨641, exclude641⟩, ⟨643, exclude643⟩, ⟨647,
    exclude647⟩, ⟨653, exclude653⟩, ⟨659, exclude659⟩, ⟨661, exclude661⟩, ⟨673, exclude673⟩, ⟨677,
    exclude677⟩, ⟨683, exclude683⟩, ⟨691, exclude691⟩]

set_option maxHeartbeats 4000000 in
-- the kernel-checked certificate needs a large elaboration budget
private lemma covered :
    (List.range 700).filter (fun b => decide (b.Prime ∧ b ≠ 2)) =
      exclusions.map Subtype.val := by decide +kernel

end Helpers

/-- **McDaniel's exponent bound for odd perfect numbers below $10^{9118}$.** If $N$ is an odd
perfect number with $N < 10^{9118}$, then $N$ has a prime divisor whose exponent in the prime
factorization of $N$ is at least $6$.

Source: Andrew Stone, *Improved Upper Bounds for Odd Perfect Numbers -- Part I*, INTEGERS 24
(2024), Article A114, Lemma 1 (v) (`integers-2024-A114-lem-1`). -/
public theorem oddPerfect_exists_six_le_factorization_of_lt (N : ℕ) (hodd : Odd N)
    (hperf : N.Perfect) (hN : N < 10 ^ 9118) :
    ∃ p ∈ N.primeFactors, 6 ≤ N.factorization p
    := by
  by_contra! hsmall
  have h : Candidate N N.minFac := ⟨hodd, hperf, rfl, hsmall⟩
  have hp := Nat.minFac_prime (show N ≠ 1 by rintro rfl; simp [Nat.Perfect] at hperf)
  have hne : N.minFac ≠ 2 := by
    intro e
    have hd := Nat.minFac_dvd N
    rw [e] at hd
    exact hodd.not_two_dvd_nat hd
  have hm : N.minFac ∈ exclusions.map Subtype.val := by
    rw [← covered]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (least_bound h hN),
      decide_eq_true ⟨hp, hne⟩⟩
  obtain ⟨b, _, he⟩ := List.mem_map.mp hm
  exact b.property N ⟨hodd, hperf, he.symm, hsmall⟩

end

end MetaMathlibExt
