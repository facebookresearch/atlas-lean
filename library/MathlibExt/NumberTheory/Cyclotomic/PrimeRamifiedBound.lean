/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import MathlibExt.NumberTheory.Cyclotomic.PrimeDivisorCongruence

/-!
# The ramified bound for prime exponents

For prime `p` and `x > 1`, except when `p = 2` and `x` is odd, the theorem gives lower bounds for
`x` and `x ^ p` using products from two prime classes. The bound for `x ^ p` counts one extra factor
`p` when `p` divides `x ^ p - 1`.
-/

namespace MetaMathlibExt

open Finset Polynomial

/-- If every element of a finite set `s` satisfies `P`, then `P` holds at its first `#s` indices,
and the product of the first `#s` elements of `P` is at most the product of `s`. -/
private theorem nth_mem_and_prod_nth_le {P : ℕ → Prop} {s : Finset ℕ} (hs : ∀ q ∈ s, P q) :
    (∀ i < #s, P (Nat.nth P i)) ∧ ∏ i ∈ range #s, Nat.nth P i ≤ ∏ q ∈ s, q := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert q s hq ih =>
    have hPq : P q := hs q (mem_insert_self q s)
    obtain ⟨-, ih⟩ := ih fun r hr => hs r (mem_insert_of_mem hr)
    have hqs : q ∉ s := fun h => (hq q h).false
    have hcount : #s ≤ Nat.count P q := by
      rw [Nat.count_eq_card_filter_range]
      exact card_le_card fun r hr =>
        mem_filter.mpr ⟨mem_range.mpr (hq r hr), hs r (mem_insert_of_mem hr)⟩
    have hcard : ∀ hf : (Set.ofPred P).Finite, Nat.count P q < #hf.toFinset :=
      fun hf => Nat.count_lt_card hf hPq
    rw [card_insert_of_notMem hqs, prod_range_succ, prod_insert hqs, mul_comm q]
    refine ⟨fun i hi => Nat.nth_mem i fun hf => ((Nat.le_of_lt_succ hi).trans hcount).trans_lt
      (hcard hf), Nat.mul_le_mul ih ?_⟩
    calc Nat.nth P #s ≤ Nat.nth P (Nat.count P q) := Nat.nth_le_nth' hcount hcard
      _ = q := Nat.nth_count hPq

/-- A prime is not congruent to `1` modulo itself. -/
private theorem not_modEq_self_one {p : ℕ} (hp : p.Prime) : ¬ Nat.ModEq p p 1 := by
  simp [Nat.ModEq, Nat.one_mod_eq_one.mpr hp.ne_one]

/-- A prime factor `q` of `x ^ p - 1` that is not congruent to `1` modulo the prime `p` divides
`x - 1`. -/
private theorem dvd_sub_one_of_dvd_pow_sub_one {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hx : 1 ≤ x) (h : q ∣ x ^ p - 1) (hq1 : ¬ Nat.ModEq p q 1) : q ∣ x - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hpow : (x : ZMod q) ^ p = 1 := by
    simpa using ((ZMod.natCast_eq_natCast_iff _ _ q).mpr
      ((Nat.modEq_iff_dvd' (one_le_pow₀ hx)).mpr h)).symm
  have hx0 : (x : ZMod q) ≠ 0 := by
    rintro h0
    rw [h0, zero_pow hp.ne_zero] at hpow
    exact zero_ne_one hpow
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow) with h1 | h1
  · rw [orderOf_eq_one_iff] at h1
    refine (Nat.modEq_iff_dvd' hx).mp ((ZMod.natCast_eq_natCast_iff _ _ q).mp ?_)
    simp [h1]
  · have hd := ZMod.orderOf_dvd_card_sub_one hx0
    rw [h1] at hd
    exact absurd ((Nat.modEq_iff_dvd' hq.one_le).mpr hd).symm hq1

/-- If a prime `p` divides `x ^ p - 1`, then `p` times the product of the prime factors of
`x ^ p - 1` divides `x ^ p - 1`. -/
private theorem mul_prod_primeFactors_dvd {p x : ℕ} (hp : p.Prime) (hx : 1 < x)
    (h : p ∣ x ^ p - 1) : p * ∏ q ∈ (x ^ p - 1).primeFactors, q ∣ x ^ p - 1 := by
  have hN : x ^ p - 1 ≠ 0 := (Nat.sub_pos_of_lt (one_lt_pow₀ hx hp.ne_zero)).ne'
  obtain ⟨t, ht⟩ := dvd_sub_one_of_dvd_pow_sub_one hp hp hx.le h (not_modEq_self_one hp)
  have hsq : p ^ 2 ∣ x ^ p - 1 := by
    have hxt : (x : ℤ) = 1 + p * t := by
      have : x = 1 + p * t := by omega
      rw [this]
      push_cast
      ring
    have hZ := dvd_sub_pow_of_dvd_sub (p := p) (a := (x : ℤ)) (b := 1)
      ⟨t, by rw [hxt]; ring⟩ 1
    have hZ' : ((p ^ 2 : ℕ) : ℤ) ∣ ((x ^ p - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (one_le_pow₀ hx.le)]
      push_cast
      simpa using hZ
    exact Int.natCast_dvd_natCast.mp hZ'
  have hmem : p ∈ (x ^ p - 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, h, hN⟩
  rw [← mul_prod_erase _ _ hmem, ← mul_assoc, ← sq]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ hsq
    ((prod_dvd_prod_of_subset _ _ _ (erase_subset _ _)).trans (Nat.prod_primeFactors_dvd _))
  refine Nat.coprime_prod_right_iff.mpr fun q hq => Nat.Coprime.pow_left 2 ?_
  exact (Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq))).mpr
    (ne_of_mem_erase hq).symm

/-- If `p` is odd or does not divide `x ^ p - 1`, then some prime factor of `x ^ p - 1` is
congruent to `1` modulo `p`. -/
private theorem exists_mem_primeFactors_modEq_one {p x : ℕ} (hp : p.Prime) (hx : 1 < x)
    (h : p ≠ 2 ∨ ¬ p ∣ x ^ p - 1) : ∃ q ∈ (x ^ p - 1).primeFactors, Nat.ModEq p q 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hN : x ^ p - 1 ≠ 0 := (Nat.sub_pos_of_lt (one_lt_pow₀ hx hp.ne_zero)).ne'
  have hGmul : (∑ i ∈ range p, x ^ i) * (x - 1) + 1 = x ^ p := by
    have := geom_sum_mul_add (x - 1) p
    rwa [Nat.sub_add_cancel hx.le] at this
  have hGdvd : (∑ i ∈ range p, x ^ i) ∣ x ^ p - 1 := ⟨x - 1, by omega⟩
  have hpG : p < ∑ i ∈ range p, x ^ i := by
    calc p = ∑ _i ∈ range p, 1 := by simp
      _ < ∑ i ∈ range p, x ^ i :=
        sum_lt_sum (fun i _ => one_le_pow₀ hx.le) ⟨1, mem_range.mpr hp.one_lt, by simpa using hx⟩
  obtain ⟨q, hq, hqp, hqG⟩ : ∃ q, q.Prime ∧ q ≠ p ∧ q ∣ ∑ i ∈ range p, x ^ i := by
    by_cases hpdvd : p ∣ ∑ i ∈ range p, x ^ i
    · have hp2 : p ≠ 2 := h.resolve_right fun h' => h' (hpdvd.trans hGdvd)
      obtain ⟨t, ht⟩ :=
        dvd_sub_one_of_dvd_pow_sub_one hp hp hx.le (hpdvd.trans hGdvd) (not_modEq_self_one hp)
      have hsq : (p : ℤ) ^ 2 ∣ ((∑ i ∈ range p, x ^ i : ℕ) : ℤ) - p := by
        have hxt : (x : ℤ) = 1 + p * t := by
          have : x = 1 + p * t := by omega
          rw [this]
          push_cast
          ring
        simpa [hxt] using odd_sq_dvd_geom_sum₂_sub (1 : ℤ) (t : ℤ) (hp.odd_of_ne_two hp2)
      obtain ⟨m, hm⟩ := hpdvd
      have hm1 : 1 < m := Nat.lt_of_mul_lt_mul_left (a := p) (by rw [mul_one, ← hm]; exact hpG)
      have hpm : ¬ p ∣ m := by
        rintro ⟨c, rfl⟩
        have h2 : (p : ℤ) ^ 2 ∣ ((∑ i ∈ range p, x ^ i : ℕ) : ℤ) := ⟨c, by rw [hm]; push_cast; ring⟩
        have h3 := dvd_sub h2 hsq
        rw [sub_sub_cancel] at h3
        have h4 : p ^ 2 ∣ p := by exact_mod_cast h3
        have := Nat.le_of_dvd hp.pos h4
        nlinarith [hp.two_le]
      obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
      exact ⟨q, hq, fun hqp => hpm (hqp ▸ hqm), hqm.trans ⟨p, by rw [hm, mul_comm]⟩⟩
    · obtain ⟨q, hq, hqG⟩ := Nat.exists_prime_and_dvd (show ∑ i ∈ range p, x ^ i ≠ 1 by
        have := hp.two_le; omega)
      exact ⟨q, hq, fun hqp => hpdvd (hqp ▸ hqG), hqG⟩
  have hGZ : ((∑ i ∈ range p, x ^ i : ℕ) : ℤ) = (cyclotomic p ℤ).eval (x : ℤ) := by
    rw [cyclotomic_prime, eval_geom_sum]
    push_cast
    rfl
  refine ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqG.trans hGdvd, hN⟩, ?_⟩
  exact prime_modEq_one_of_dvd_cyclotomic_eval hq hp hqp (hGZ ▸ Int.natCast_dvd_natCast.mpr hqG)

/-- The `p`-ramified bound (Theorem 2 for prime `n = p`). For a prime `p`, `x > 1` and
`ω_p = ω(x^p - 1)`, let `r_{i,0}` and `r_{j,1}` enumerate the primes `≢ 1` and `≡ 1 (mod p)`
(`Nat.nth`, `0`-indexed here), `p = r_{b,0}`, `R^0_k = ∏_{i < k} r_{i,0}` and
`R^1_k = ∏_{j < ω_p - k} r_{j,1}`. The source's minima over `k ∈ [0, k') ∪ [k', ω_p)` (with
`k' = b + 1`) are stated as the existence of `k < ω_p` meeting both bounds, the second after
raising to the `p`-th power; `p^{-1} R^0_{k+1}` is written as the product over
`{0, …, k} \ {b}`. If `p ∤ x^p - 1`: `k ≤ b` gives `1 + R^0_k ≤ x`, `1 + R^0_k R^1_k ≤ x^p`, and
`k > b` gives `1 + p^{-1} R^0_{k+1} ≤ x`, `1 + p^{-1} R^0_{k+1} R^1_k ≤ x^p`. If `p ∣ x^p - 1`:
`k ≤ b` gives `1 + p R^0_{k-1} ≤ x`, `1 + p^2 R^0_{k-1} R^1_k ≤ x^p`, and `k > b` gives
`1 + R^0_k ≤ x`, `1 + p R^0_k R^1_k ≤ x^p`. The divisible case requires `p ≠ 2` and has `k > 0`:
`R^0_{-1}` is undefined at `k = 0`, and for `p = 2`, `x = 3` (`x^2 - 1 = 8`, `ω_2 = 1`) the only
admitted `k = 0` fails under any reading (with `R^0_{-1} := 1` the second bound reads
`1 + 4 · 3 = 13 ≤ 9`). The source's factors are all primes, and since `Nat.nth` returns `0`
past the end of a finite set, the statement requires every factor to be a genuine (positive)
element of its prime class.

Source: Gustav Kjærbye Bagger, *Hybrid Bounds for Prime Divisors*, INTEGERS 26 (2026),
Article A95, Proposition 3 (`integers-2026-A95-prop-3`). -/
public theorem prime_ramified_bound {p : ℕ} (hp : p.Prime) {x : ℕ} (hx : 1 < x) {b : ℕ}
    (hb : Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq p ρ 1) b = p) :
    let ω := (x ^ p - 1).primeFactors.card
    let r₀ : ℕ → ℕ := Nat.nth (fun ρ => ρ.Prime ∧ ¬ Nat.ModEq p ρ 1)
    let R₀ : ℕ → ℕ := fun k => ∏ i ∈ Finset.range k, r₀ i
    let S₀ : ℕ → ℕ := fun k => ∏ i ∈ (Finset.range (k + 1)).erase b, r₀ i
    let R₁ : ℕ → ℕ := fun k =>
      ∏ j ∈ Finset.range (ω - k), Nat.nth (fun ρ => ρ.Prime ∧ Nat.ModEq p ρ 1) j
    (¬ p ∣ x ^ p - 1 → ∃ k < ω,
      if k ≤ b then (∀ i < k, 0 < r₀ i) ∧ 1 + R₀ k ≤ x ∧ 1 + R₀ k * R₁ k ≤ x ^ p
      else (∀ i ≤ k, i ≠ b → 0 < r₀ i) ∧ 1 + S₀ k ≤ x ∧ 1 + S₀ k * R₁ k ≤ x ^ p) ∧
    (p ≠ 2 → p ∣ x ^ p - 1 → ∃ k, 0 < k ∧ k < ω ∧
      if k ≤ b then (∀ i < k - 1, 0 < r₀ i) ∧ 1 + p * R₀ (k - 1) ≤ x ∧
        1 + p ^ 2 * R₀ (k - 1) * R₁ k ≤ x ^ p
      else (∀ i < k, 0 < r₀ i) ∧ 1 + R₀ k ≤ x ∧ 1 + p * R₀ k * R₁ k ≤ x ^ p) := by
  intro ω r₀ R₀ S₀ R₁
  classical
  have hxp : 1 ≤ x ^ p := one_le_pow₀ hx.le
  have hN : x ^ p - 1 ≠ 0 := (Nat.sub_pos_of_lt (one_lt_pow₀ hx hp.ne_zero)).ne'
  -- The prime factors of `x ^ p - 1` that are not, and those that are, `1` modulo `p`.
  obtain ⟨T₀, hT₀⟩ : ∃ T : Finset ℕ,
      T = (x ^ p - 1).primeFactors.filter fun q => ¬ Nat.ModEq p q 1 := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ T : Finset ℕ,
      T = (x ^ p - 1).primeFactors.filter fun q => Nat.ModEq p q 1 := ⟨_, rfl⟩
  have hcard : #T₀ + #T₁ = ω := by
    rw [hT₀, hT₁, add_comm]
    exact card_filter_add_card_filter_not _
  have hsplit : (∏ q ∈ T₀, q) * ∏ q ∈ T₁, q = ∏ q ∈ (x ^ p - 1).primeFactors, q := by
    rw [hT₀, hT₁, mul_comm]
    exact prod_filter_mul_prod_filter_not _ _ _
  have hmem₀ : ∀ q ∈ T₀, q ∈ (x ^ p - 1).primeFactors := fun q hq => by
    rw [hT₀] at hq
    exact (mem_filter.mp hq).1
  have hP₀ : ∀ q ∈ T₀, q.Prime ∧ ¬ Nat.ModEq p q 1 := fun q hq => by
    refine ⟨Nat.prime_of_mem_primeFactors (hmem₀ q hq), ?_⟩
    rw [hT₀] at hq
    exact (mem_filter.mp hq).2
  have hP₁ : ∀ q ∈ T₁, q.Prime ∧ Nat.ModEq p q 1 := fun q hq => by
    rw [hT₁] at hq
    exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
  have hT₀le : ∏ q ∈ T₀, q ≤ x - 1 := by
    refine Nat.le_of_dvd (by omega) (prod_primes_dvd _ (fun q hq => (hP₀ q hq).1.prime) ?_)
    exact fun q hq => dvd_sub_one_of_dvd_pow_sub_one hp (hP₀ q hq).1 hx.le
      (Nat.dvd_of_mem_primeFactors (hmem₀ q hq)) (hP₀ q hq).2
  have hSle : ∏ q ∈ (x ^ p - 1).primeFactors, q ≤ x ^ p - 1 :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
  have hlt : (p ≠ 2 ∨ ¬ p ∣ x ^ p - 1) → #T₀ < ω := by
    intro h
    obtain ⟨q, hq, hq1⟩ := exists_mem_primeFactors_modEq_one hp hx h
    have : 0 < #T₁ := card_pos.mpr ⟨q, by rw [hT₁]; exact mem_filter.mpr ⟨hq, hq1⟩⟩
    omega
  have hR₁ : R₁ #T₀ ≤ ∏ q ∈ T₁, q := by
    change ∏ j ∈ range (ω - #T₀), Nat.nth (fun ρ => ρ.Prime ∧ Nat.ModEq p ρ 1) j ≤ _
    rw [show ω - #T₀ = #T₁ by omega]
    exact (nth_mem_and_prod_nth_le hP₁).2
  obtain ⟨hpos, hR₀'⟩ := nth_mem_and_prod_nth_le hP₀
  have hR₀ : R₀ #T₀ ≤ ∏ q ∈ T₀, q := hR₀'
  refine ⟨fun hndvd => ⟨#T₀, hlt (Or.inr hndvd), ?_⟩, fun hp2 hdvd => ?_⟩
  · split_ifs with hkb
    · refine ⟨fun i hi => (hpos i hi).1.pos, by omega, ?_⟩
      have := Nat.mul_le_mul hR₀ hR₁
      rw [hsplit] at this
      omega
    · -- Put `p` back among the primes not congruent to `1` modulo `p`.
      have hpT₀ : p ∉ T₀ := fun h => hndvd (Nat.dvd_of_mem_primeFactors (hmem₀ p h))
      have hU : ∀ q ∈ insert p T₀, q.Prime ∧ ¬ Nat.ModEq p q 1 := by
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact ⟨hp, not_modEq_self_one hp⟩
        · exact hP₀ q hq
      obtain ⟨hposU, hprodU⟩ := nth_mem_and_prod_nth_le hU
      rw [card_insert_of_notMem hpT₀] at hposU hprodU
      rw [prod_insert hpT₀, ← mul_prod_erase _ _ (mem_range.mpr (by omega : b < #T₀ + 1)),
        hb] at hprodU
      have hS₀ : S₀ #T₀ ≤ ∏ q ∈ T₀, q := Nat.le_of_mul_le_mul_left hprodU hp.pos
      refine ⟨fun i hi _ => (hposU i (by omega)).1.pos, by omega, ?_⟩
      have := Nat.mul_le_mul hS₀ hR₁
      rw [hsplit] at this
      omega
  · have hpT₀ : p ∈ T₀ := by
      rw [hT₀]
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hdvd, hN⟩, not_modEq_self_one hp⟩
    have hpS : p * ∏ q ∈ (x ^ p - 1).primeFactors, q ≤ x ^ p - 1 :=
      Nat.le_of_dvd (by omega) (mul_prod_primeFactors_dvd hp hx hdvd)
    have herase : p * ∏ q ∈ T₀.erase p, q = ∏ q ∈ T₀, q := mul_prod_erase T₀ (fun q => q) hpT₀
    refine ⟨#T₀, card_pos.mpr ⟨p, hpT₀⟩, hlt (Or.inl hp2), ?_⟩
    split_ifs with hkb
    · -- Take `p` out of the primes not congruent to `1` modulo `p`.
      obtain ⟨hposE, hprodE⟩ := nth_mem_and_prod_nth_le fun q hq => hP₀ q (mem_of_mem_erase hq)
      rw [card_erase_of_mem hpT₀] at hposE hprodE
      have hRE : R₀ (#T₀ - 1) ≤ ∏ q ∈ T₀.erase p, q := hprodE
      refine ⟨fun i hi => (hposE i hi).1.pos, ?_, ?_⟩
      · have := Nat.mul_le_mul_left p hRE
        omega
      · have := Nat.mul_le_mul (Nat.mul_le_mul_left (p ^ 2) hRE) hR₁
        have h' : p ^ 2 * (∏ q ∈ T₀.erase p, q) * ∏ q ∈ T₁, q =
            p * ∏ q ∈ (x ^ p - 1).primeFactors, q := by
          rw [← hsplit, ← herase]
          ring
        rw [h'] at this
        omega
    · refine ⟨fun i hi => (hpos i hi).1.pos, by omega, ?_⟩
      have := Nat.mul_le_mul (Nat.mul_le_mul_left p hR₀) hR₁
      have h' : p * (∏ q ∈ T₀, q) * ∏ q ∈ T₁, q = p * ∏ q ∈ (x ^ p - 1).primeFactors, q := by
        rw [mul_assoc, hsplit]
      rw [h'] at this
      omega

end MetaMathlibExt
