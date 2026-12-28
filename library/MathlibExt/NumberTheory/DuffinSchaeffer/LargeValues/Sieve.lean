/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.Arithmetic
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient

/-!
# Elementary sieve bounds for the large-values case of the Duffin–Schaeffer conjecture

Counting lemmas used to bound the overlaps of the sets $\mathcal{A}_q$ when
$\psi(q) \ge 1/2$ (D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*,
Ann. of Math. 192 (2020), Lemma 5.2, after A. D. Pollington and R. C. Vaughan, *The
$k$-dimensional Duffin and Schaeffer conjecture*, Mathematika 37 (1990), 190–200).

## Main results

* `card_nonroot_le_sub_one`, `card_nonroot_le_sub_two`: the number of residues at which a
  product of two linear forms is a unit modulo a prime.
* `card_coprime_Icc_le`: Legendre's bound for integers coprime to `n` in an interval.
* `card_Icc_int_le`: integers in `[-N, N]` coprime to `n` and divisible by given primes.
* `two_pow_card_primeFactors_le`: `2^{ω(n)} ≪ n^{1/4} ∏_{p ∣ n} (1 - 1/p)`.
* `prod_ite_dvd_eq_sum`, `sum_weight_mul_rpow_le`: expansion of
  `∏_{p ∈ D, p ∤ m} (1 - 1/p)` over the subsets of `D` and the weighted sums it produces.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer.LargeValues

open Finset

/-- If the prime `p` does not divide `Q`, some `0 ≤ u < p` has `p ∣ A + Q u`. -/
private lemma exists_lt_dvd_add_mul {p : ℕ} (hp : p.Prime) {Q : ℕ} (hQ : ¬ p ∣ Q) (A : ℤ) :
    ∃ u < p, (p : ℤ) ∣ A + Q * (u : ℤ) := by
  have := Fact.mk hp
  have hQ0 : (Q : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  refine ⟨(-(A : ZMod p) * (Q : ZMod p)⁻¹).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  field_simp
  ring

/-- If the prime `p` does not divide both `Q` and `R`, at most `p - 1` residues `0 ≤ u < p`
have `p ∤ (A + Q u)(B + R u)`. -/
lemma card_nonroot_le_sub_one {p : ℕ} (hp : p.Prime) (A B : ℤ) {Q R : ℕ}
    (hQR : ¬ (p ∣ Q ∧ p ∣ R)) :
    #((range p).filter fun u : ℕ ↦ ¬ (p : ℤ) ∣ (A + Q * (u : ℤ)) * (B + R * (u : ℤ))) ≤ p - 1 := by
  have : ∃ u < p, (p : ℤ) ∣ (A + Q * (u : ℤ)) * (B + R * (u : ℤ)) := by
    by_cases hQ : p ∣ Q
    · have hR : ¬ p ∣ R := fun h ↦ hQR ⟨hQ, h⟩
      obtain ⟨u, hu, h⟩ := exists_lt_dvd_add_mul hp hR B
      exact ⟨u, hu, h.mul_left _⟩
    · obtain ⟨u, hu, h⟩ := exists_lt_dvd_add_mul hp hQ A
      exact ⟨u, hu, h.mul_right _⟩
  obtain ⟨u, hu, h⟩ := this
  calc _ ≤ #((range p).erase u) := by
        apply card_le_card
        intro x hx
        simp only [mem_filter, mem_range] at hx
        exact mem_erase.2 ⟨fun hxu ↦ hx.2 (hxu ▸ h), mem_range.2 hx.1⟩
    _ = p - 1 := by rw [card_erase_of_mem (mem_range.2 hu), card_range]

/-- If the prime `p` divides none of `Q`, `R` and `A R - B Q`, at most `p - 2` residues
`0 ≤ u < p` have `p ∤ (A + Q u)(B + R u)`. -/
lemma card_nonroot_le_sub_two {p : ℕ} (hp : p.Prime) (A B : ℤ) {Q R : ℕ}
    (hQ : ¬ p ∣ Q) (hR : ¬ p ∣ R) (hm : ¬ (p : ℤ) ∣ A * R - B * Q) :
    #((range p).filter fun u : ℕ ↦ ¬ (p : ℤ) ∣ (A + Q * (u : ℤ)) * (B + R * (u : ℤ))) ≤ p - 2 := by
  obtain ⟨u, hu, h⟩ := exists_lt_dvd_add_mul hp hQ A
  obtain ⟨v, hv, h'⟩ := exists_lt_dvd_add_mul hp hR B
  have huv : u ≠ v := by
    rintro rfl
    apply hm
    have : A * R - B * Q = (A + Q * u) * R - (B + R * u) * Q := by ring
    rw [this]
    exact dvd_sub (h.mul_right _) (h'.mul_right _)
  calc _ ≤ #(((range p).erase u).erase v) := by
        apply card_le_card
        intro x hx
        simp only [mem_filter, mem_range] at hx
        refine mem_erase.2 ⟨fun hxv ↦ hx.2 (hxv ▸ h'.mul_left _), mem_erase.2
          ⟨fun hxu ↦ hx.2 (hxu ▸ h.mul_right _), mem_range.2 hx.1⟩⟩
    _ = p - 2 := by
        rw [card_erase_of_mem (mem_erase.2 ⟨huv.symm, mem_range.2 hv⟩),
          card_erase_of_mem (mem_range.2 hu), card_range]; omega

/-- For `n ≠ 0`, `a` is coprime to `n` if and only if no prime factor of `n` divides `a`. -/
private lemma coprime_iff_forall_primeFactors {a n : ℕ} (hn : n ≠ 0) :
    a.Coprime n ↔ ∀ p ∈ n.primeFactors, ¬ p ∣ a := by
  constructor
  · intro h p hp hpa
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h hpa (Nat.dvd_of_mem_primeFactors hp))
  · intro h
    exact Nat.coprime_of_dvd fun k hk hka hkn ↦ h k (Nat.mem_primeFactors.2 ⟨hk, hkn, hn⟩) hka

/-- A product of distinct primes divides `m` if and only if each of them does. -/
private lemma forall_dvd_iff_prod_dvd {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (m : ℕ) :
    (∀ p ∈ T, p ∣ m) ↔ (∏ p ∈ T, p) ∣ m :=
  ⟨fun h ↦ Finset.prod_primes_dvd m (fun p hp ↦ (hT p hp).prime) h,
    fun h _ hp ↦ (dvd_prod_of_mem _ hp).trans h⟩

/-- The alternating sum `∑_{T ⊆ s} (-1)^{|T|} / ∏_{p ∈ T} p` equals `∏_{p ∈ s} (1 - 1/p)`. -/
private lemma sum_powerset_neg_one_pow_div (s : Finset ℕ) :
    ∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card / ∏ p ∈ T, (p : ℝ) = ∏ p ∈ s, (1 - 1 / (p : ℝ)) := by
  have := Finset.prod_add (fun p : ℕ ↦ -(1 / (p : ℝ))) (fun _ ↦ (1 : ℝ)) s
  simp only [prod_const_one, mul_one] at this
  rw [show ∏ p ∈ s, (1 - 1 / (p : ℝ)) = ∏ p ∈ s, (-(1 / (p : ℝ)) + 1) from
    prod_congr rfl fun p _ ↦ by ring, this]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [prod_neg, prod_div_distrib, prod_const_one]; ring

/-- **Legendre's bound.** The number of `1 ≤ m ≤ M` coprime to `n ≠ 0` is at most
`M ∏_{p ∣ n} (1 - 1/p) + 2^{ω(n)}`. -/
lemma card_coprime_Icc_le (M n : ℕ) (hn : n ≠ 0) :
    (#{m ∈ Icc 1 M | m.Coprime n} : ℝ) ≤
      M * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) + 2 ^ n.primeFactors.card := by
  classical
  set P := n.primeFactors with hPdef
  have hPp : ∀ T ∈ P.powerset, ∀ p ∈ T, p.Prime := fun T hT p hp ↦
    Nat.prime_of_mem_primeFactors (mem_powerset.1 hT hp)
  -- indicator expansion
  have hind : ∀ m, ((if m.Coprime n then 1 else 0 : ℝ)) =
      ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * if (∏ p ∈ T, p) ∣ m then 1 else 0 := by
    intro m
    have h1 : ((if m.Coprime n then 1 else 0 : ℝ)) =
        ∏ p ∈ P, (-(if p ∣ m then 1 else 0) + 1 : ℝ) := by
      by_cases h : m.Coprime n
      · rw [ite_eq_left h]
        have h := (coprime_iff_forall_primeFactors hn).1 h
        exact (prod_eq_one fun p hp ↦ by simp [h p hp]).symm
      · rw [ite_eq_right h]
        rw [coprime_iff_forall_primeFactors hn] at h
        push Not at h
        obtain ⟨p, hp, hpm⟩ := h
        exact (prod_eq_zero hp (by simp [hpm])).symm
    rw [h1, prod_add]
    refine sum_congr rfl fun T hT ↦ ?_
    rw [prod_const_one, mul_one, prod_neg]
    congr 1
    by_cases h : (∏ p ∈ T, p) ∣ m
    · rw [ite_eq_left h]
      have h := (forall_dvd_iff_prod_dvd (hPp T hT) m).2 h
      exact prod_eq_one fun p hp ↦ by simp [h p hp]
    · rw [ite_eq_right h]
      rw [← forall_dvd_iff_prod_dvd (hPp T hT) m] at h
      push Not at h
      obtain ⟨p, hp, hpm⟩ := h
      exact prod_eq_zero hp (by simp [hpm])
  have hcount : (#{m ∈ Icc 1 M | m.Coprime n} : ℝ) =
      ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * ((M / ∏ p ∈ T, p : ℕ) : ℝ) := by
    rw [natCast_card_filter]
    simp_rw [hind]
    rw [sum_comm]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [← mul_sum]
    congr 1
    rw [← natCast_card_filter, show Icc 1 M = Ioc 0 M by ext; simp; omega,
      Nat.Ioc_filter_dvd_card_eq_div]
  rw [hcount, ← sum_powerset_neg_one_pow_div, mul_sum]
  have h2 : (2 : ℝ) ^ P.card = ∑ T ∈ P.powerset, (1 : ℝ) := by
    rw [sum_const, card_powerset, nsmul_eq_mul, mul_one]; push_cast; ring
  rw [h2, ← sum_add_distrib]
  refine sum_le_sum fun T hT ↦ ?_
  have he : (0 : ℝ) < ∏ p ∈ T, (p : ℝ) :=
    prod_pos fun p hp ↦ by exact_mod_cast (hPp T hT p hp).pos
  have he' : (∏ p ∈ T, (p : ℝ)) = ((∏ p ∈ T, p : ℕ) : ℝ) := by push_cast; rfl
  set e := ∏ p ∈ T, p with hedef
  have hx1 : ((M / e : ℕ) : ℝ) ≤ M / e := by rw [← he']; rw [he'] at he ⊢; exact Nat.cast_div_le
  have hx2 : (M : ℝ) / e - 1 ≤ ((M / e : ℕ) : ℝ) := by
    rw [he'] at he
    have hdm := Nat.div_add_mod M e
    have hlt := Nat.mod_lt M (by exact_mod_cast he : 0 < e)
    have : (M : ℝ) = e * (M / e : ℕ) + (M % e : ℕ) := by exact_mod_cast hdm.symm
    rw [sub_le_iff_le_add, div_le_iff₀ he, this]
    have : ((M % e : ℕ) : ℝ) ≤ e := by exact_mod_cast hlt.le
    nlinarith
  rw [he']
  have k1 : (M : ℝ) * (1 / e) = M / e := by ring
  have k2 : (M : ℝ) * (-1 / e) = -(M / e) := by ring
  rcases neg_one_pow_eq_or ℝ T.card with h | h <;> rw [h] <;> linarith

/-- For a finite set `T` of primes, the number of integers `m ∈ [-N, N]` with `gcd(m, n) = 1`
that are divisible by every prime of `T` is at most `[n = 1] + 2 #{1 ≤ m' ≤ N / e : gcd(m', n) = 1}`
with `e = ∏_{p ∈ T} p`: such an `m` is `0` (only when `n = 1`) or `±e m'`. -/
lemma card_Icc_int_le (N n : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    #{m ∈ Icc (-(N : ℤ)) N | Int.gcd m n = 1 ∧ ∀ p ∈ T, (p : ℤ) ∣ m} ≤
      (if n = 1 then 1 else 0) + 2 * #{m' ∈ Icc 1 (N / ∏ p ∈ T, p) | m'.Coprime n} := by
  classical
  set A := {m ∈ Icc (-(N : ℤ)) N | Int.gcd m n = 1 ∧ ∀ p ∈ T, (p : ℤ) ∣ m} with hA
  set B := {m' ∈ Icc 1 (N / ∏ p ∈ T, p) | m'.Coprime n} with hB
  set e := ∏ p ∈ T, p with he
  have he0 : 0 < e := prod_pos fun p hp ↦ (hT p hp).pos
  have hsplit : A ⊆ A.filter (· = 0) ∪ (A.filter (0 < ·) ∪ A.filter (· < 0)) := by
    intro m hm
    rcases lt_trichotomy m 0 with h | h | h
    · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hm, h⟩))
    · exact mem_union_left _ (mem_filter.2 ⟨hm, h⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hm, h⟩))
  -- the image `m ↦ |m| / e` lands in `B`
  have hmapB : ∀ m ∈ A, m ≠ 0 → m.natAbs / e ∈ B := by
    intro m hm hm0
    simp only [hA, mem_filter, mem_Icc] at hm
    obtain ⟨⟨h1, h2⟩, hg, hdvd⟩ := hm
    have hdvd' : e ∣ m.natAbs := (forall_dvd_iff_prod_dvd hT _).1 fun p hp ↦
      Int.natCast_dvd.1 (hdvd p hp)
    have habs : m.natAbs ≤ N := by omega
    have hpos : 0 < m.natAbs := Int.natAbs_pos.2 hm0
    simp only [hB, mem_filter, mem_Icc]
    refine ⟨⟨(Nat.one_le_div_iff he0).2 (Nat.le_of_dvd hpos hdvd'),
      Nat.div_le_div_right habs⟩, ?_⟩
    have : m.natAbs.Coprime n := by rw [Int.gcd] at hg; simpa using hg
    exact Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hdvd') this
  have hinj : ∀ m ∈ A, ∀ m' ∈ A, m.natAbs / e = m'.natAbs / e → m.natAbs = m'.natAbs := by
    intro m hm m' hm' h
    simp only [hA, mem_filter] at hm hm'
    have d1 : e ∣ m.natAbs := (forall_dvd_iff_prod_dvd hT _).1 fun p hp ↦
      Int.natCast_dvd.1 (hm.2.2 p hp)
    have d2 : e ∣ m'.natAbs := (forall_dvd_iff_prod_dvd hT _).1 fun p hp ↦
      Int.natCast_dvd.1 (hm'.2.2 p hp)
    exact (Nat.div_left_inj d1 d2).1 h
  have hpos : #(A.filter (0 < ·)) ≤ #B := by
    refine card_le_card_of_injOn (fun m ↦ m.natAbs / e) (fun m hm ↦ ?_) ?_
    · simp only [coe_filter, Set.mem_ofPred_eq] at hm
      exact hmapB m hm.1 hm.2.ne'
    · intro m hm m' hm' h
      simp only [coe_filter, Set.mem_ofPred_eq] at hm hm'
      have := hinj m hm.1 m' hm'.1 h
      omega
  have hneg : #(A.filter (· < 0)) ≤ #B := by
    refine card_le_card_of_injOn (fun m ↦ m.natAbs / e) (fun m hm ↦ ?_) ?_
    · simp only [coe_filter, Set.mem_ofPred_eq] at hm
      exact hmapB m hm.1 hm.2.ne
    · intro m hm m' hm' h
      simp only [coe_filter, Set.mem_ofPred_eq] at hm hm'
      have := hinj m hm.1 m' hm'.1 h
      omega
  have hzero : #(A.filter (· = 0)) ≤ if n = 1 then 1 else 0 := by
    split_ifs with hn
    · exact card_le_one.2 fun a ha b hb ↦ by
        simp only [mem_filter] at ha hb; rw [ha.2, hb.2]
    · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      intro m hm h0
      simp only [hA, mem_filter] at hm
      rw [h0, Int.gcd_zero_left] at hm
      exact hn (by exact_mod_cast hm.2.1)
  calc #A ≤ #(A.filter (· = 0) ∪ (A.filter (0 < ·) ∪ A.filter (· < 0))) := card_le_card hsplit
    _ ≤ #(A.filter (· = 0)) + (#(A.filter (0 < ·)) + #(A.filter (· < 0))) :=
        (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    _ ≤ _ := by omega

/-- `(2p/(p-1))^4 ≤ 256 p` for `p ≥ 2`. -/
private lemma pow_four_factor_le {p : ℝ} (hp : 2 ≤ p) : (2 * p / (p - 1)) ^ 4 ≤ 256 * p := by
  have h1 : 0 < p - 1 := by linarith
  have : 2 * p / (p - 1) ≤ 4 := by rw [div_le_iff₀ h1]; linarith
  have h0 : 0 ≤ 2 * p / (p - 1) := by positivity
  calc (2 * p / (p - 1)) ^ 4 ≤ 4 ^ 4 := by gcongr
    _ ≤ 256 * p := by nlinarith

/-- `(2p/(p-1))^4 ≤ p` for `p ≥ 23`. -/
private lemma pow_four_factor_le' {p : ℝ} (hp : 23 ≤ p) : (2 * p / (p - 1)) ^ 4 ≤ p := by
  have h1 : 0 < p - 1 := by linarith
  rw [div_pow, div_le_iff₀ (by positivity)]
  set x := p - 1 with hx
  have hp' : p = x + 1 := by ring
  rw [hp']
  have hx22 : 22 ≤ x := by linarith
  have h3 : 0 < x ^ 3 := by positivity
  have h2 : 0 < x ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx22 h3.le, mul_le_mul_of_nonneg_left hx22 h2.le,
    mul_le_mul_of_nonneg_left hx22 h1.le]

/-- For `n ≠ 0` and `X ≥ 0` with `n ≤ X²`, `2^{ω(n)} ≤ 256^6 √X ∏_{p ∣ n} (1 - 1/p)`, where
`ω(n)` is the number of prime factors of `n` (a form of `2^{ω(n)} ∏_{p ∣ n} p/(p-1) ≪ n^{1/4}`). -/
lemma two_pow_card_primeFactors_le {n : ℕ} (hn : n ≠ 0) {X : ℝ} (hX : 0 ≤ X)
    (hnX : (n : ℝ) ≤ X ^ 2) :
    (2 : ℝ) ^ n.primeFactors.card ≤
      256 ^ 6 * Real.sqrt X * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  set S := n.primeFactors
  have hp2 : ∀ p ∈ S, (2 : ℝ) ≤ p := fun p hp ↦ by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  set y := ∏ p ∈ S, (2 * (p : ℝ) / (p - 1)) with hy
  have hy0 : 0 ≤ y := prod_nonneg fun p hp ↦ by
    have := hp2 p hp; exact div_nonneg (by linarith) (by linarith)
  have hyeq : (2 : ℝ) ^ S.card = y * ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    rw [hy, ← prod_mul_distrib, ← prod_const]
    refine prod_congr rfl fun p hp ↦ ?_
    have := hp2 p hp
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  -- fourth power bound
  have h4 : y ^ 4 ≤ 256 ^ 23 * n := by
    rw [hy, ← prod_pow]
    calc ∏ p ∈ S, (2 * (p : ℝ) / (p - 1)) ^ 4
        ≤ ∏ p ∈ S, ((if p < 23 then (256 : ℝ) else 1) * p) := by
          refine prod_le_prod₀ (fun p hp ↦ by
            have := hp2 p hp; exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 4)
            fun p hp ↦ ?_
          split_ifs with h
          · exact pow_four_factor_le (hp2 p hp)
          · rw [one_mul]; exact pow_four_factor_le' (by exact_mod_cast not_lt.1 h)
      _ = (∏ p ∈ S, (if p < 23 then (256 : ℝ) else 1)) * ∏ p ∈ S, (p : ℝ) := prod_mul_distrib
      _ ≤ 256 ^ 23 * n := by
          have hc : #({p ∈ S | p < 23}) ≤ 23 :=
            (card_le_card fun p hp ↦ by
              simp only [mem_filter] at hp; exact mem_range.2 hp.2).trans (card_range 23).le
          have h1 : (∏ p ∈ S, (if p < 23 then (256 : ℝ) else 1)) ≤ 256 ^ 23 := by
            rw [prod_ite, prod_const_one, mul_one, prod_const]
            exact pow_le_pow_right₀ (by norm_num) hc
          have h2 : ∏ p ∈ S, (p : ℝ) ≤ n := by
            rw [← Nat.cast_prod]
            exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
          exact mul_le_mul h1 h2 (prod_nonneg fun p _ ↦ by positivity) (by norm_num)
  have hy2 : y ^ 2 ≤ 256 ^ 12 * X := by
    have : (y ^ 2) ^ 2 ≤ (256 ^ 12 * X) ^ 2 := by
      calc (y ^ 2) ^ 2 = y ^ 4 := by ring
        _ ≤ 256 ^ 23 * (n : ℝ) := h4
        _ ≤ 256 ^ 24 * X ^ 2 := by nlinarith
        _ = (256 ^ 12 * X) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this
  have hyX : y ≤ 256 ^ 6 * Real.sqrt X := by
    rw [show (256 : ℝ) ^ 6 = Real.sqrt (256 ^ 12) by
      rw [show (256 : ℝ) ^ 12 = (256 ^ 6) ^ 2 by ring, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    exact Real.le_sqrt_of_sq_le hy2
  rw [hyeq]
  exact mul_le_mul_of_nonneg_right hyX (prod_nonneg fun p hp ↦ by
    have := hp2 p hp; rw [sub_nonneg, div_le_one (by linarith)]; linarith)

/-- **Expansion over subsets.** For a finite set `D` of natural numbers and an integer `m`,
`∏_{p ∈ D, p ∤ m} (1 - 1/p) = ∑_{T ⊆ D, (∀ p ∈ T, p ∣ m)} primeWeight D T`. -/
lemma prod_ite_dvd_eq_sum (D : Finset ℕ) (m : ℤ) :
    ∏ p ∈ D, (if ¬ (p : ℤ) ∣ m then 1 - 1 / (p : ℝ) else 1) =
      ∑ T ∈ D.powerset, primeWeight D T * if ∀ p ∈ T, (p : ℤ) ∣ m then 1 else 0 := by
  classical
  have := Finset.prod_add (fun p : ℕ ↦ (if (p : ℤ) ∣ m then 1 else 0) * (1 / (p : ℝ)))
    (fun p ↦ 1 - 1 / (p : ℝ)) D
  rw [show ∏ p ∈ D, (if ¬ (p : ℤ) ∣ m then 1 - 1 / (p : ℝ) else 1) =
      ∏ p ∈ D, ((if (p : ℤ) ∣ m then 1 else 0) * (1 / (p : ℝ)) + (1 - 1 / (p : ℝ))) from
    prod_congr rfl fun p _ ↦ by split_ifs <;> ring, this]
  refine sum_congr rfl fun T _ ↦ ?_
  unfold primeWeight
  rw [prod_mul_distrib]
  by_cases h : ∀ p ∈ T, (p : ℤ) ∣ m
  · rw [prod_eq_one (fun p hp ↦ by simp [h p hp]), ite_eq_left h]; ring
  · push Not at h
    obtain ⟨p, hp, hpm⟩ := h
    rw [prod_eq_zero hp (by simp [hpm])]
    simp only [zero_mul, mul_ite, mul_one, mul_zero]
    rw [ite_eq_right]; push Not; exact ⟨p, hp, hpm⟩

/-- Weighted sums `∑_T w(T) ∏_{p ∈ T} f(p)` are products over `D`. -/
private lemma sum_weight_mul_prod (D : Finset ℕ) (f : ℕ → ℝ) :
    ∑ T ∈ D.powerset, primeWeight D T * ∏ p ∈ T, f p =
      ∏ p ∈ D, (f p / p + (1 - 1 / (p : ℝ))) := by
  classical
  rw [Finset.prod_add]
  refine sum_congr rfl fun T _ ↦ ?_
  unfold primeWeight
  rw [mul_right_comm, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun p _ ↦ by ring

/-- If `∑_{p ∈ D} x_p ≤ S`, the product `∏_{p ∈ D} (1 + x_p)` is at most `exp S`. -/
private lemma prod_one_add_le_exp {D : Finset ℕ} {x : ℕ → ℝ} (hx : ∀ p ∈ D, 0 ≤ x p) {S : ℝ}
    (hS : ∑ p ∈ D, x p ≤ S) : ∏ p ∈ D, (1 + x p) ≤ Real.exp S := by
  calc ∏ p ∈ D, (1 + x p) ≤ ∏ p ∈ D, Real.exp (x p) :=
        prod_le_prod₀ (fun p hp ↦ by linarith [hx p hp]) fun p _ ↦ by
          linarith [Real.add_one_le_exp (x p)]
    _ = Real.exp (∑ p ∈ D, x p) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp S := Real.exp_le_exp.2 hS

/-- The constant `K_s = exp (2 ∑_n n^{-(1+s)})` of `sum_weight_mul_rpow_le`. -/
noncomputable def weightConst (s : ℝ) : ℝ := Real.exp (2 * ∑' n : ℕ, ((n : ℝ) ^ (1 + s))⁻¹)

/-- A weighted sum bound: for a finite set `D` of integers `≥ 2` and `s > 0`,
`∑_{T ⊆ D} primeWeight D T ∏_{p ∈ T} p^{-s} ≤ K_s ∏_{p ∈ D} (1 - 1/p)` with
`K_s = exp (2 ∑_n n^{-(1+s)})`. -/
lemma sum_weight_mul_rpow_le (D : Finset ℕ) (hD : ∀ p ∈ D, 2 ≤ p) {s : ℝ} (hs : 0 < s) :
    ∑ T ∈ D.powerset, primeWeight D T * ∏ p ∈ T, ((p : ℝ) ^ s)⁻¹ ≤
      weightConst s * ∏ p ∈ D, (1 - 1 / (p : ℝ)) := by
  rw [sum_weight_mul_prod, weightConst]
  have hp2 : ∀ p ∈ D, (2 : ℝ) ≤ p := fun p hp ↦ by exact_mod_cast hD p hp
  set x : ℕ → ℝ := fun p ↦ ((p : ℝ) ^ s)⁻¹ / (p - 1) with hx
  have hfac : ∀ p ∈ D, ((p : ℝ) ^ s)⁻¹ / p + (1 - 1 / (p : ℝ)) = (1 - 1 / p) * (1 + x p) := by
    intro p hp
    have := hp2 p hp
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) ≠ 0 := by linarith
    simp only [hx]
    field_simp
    ring
  rw [prod_congr rfl hfac, prod_mul_distrib, mul_comm]
  have hpos : 0 ≤ ∏ p ∈ D, (1 - 1 / (p : ℝ)) := prod_nonneg fun p hp ↦ by
    have := hp2 p hp; rw [sub_nonneg, div_le_one (by linarith)]; linarith
  refine mul_le_mul_of_nonneg_right (prod_one_add_le_exp (fun p hp ↦ ?_) ?_) hpos
  · have := hp2 p hp; simp only [hx]; exact div_nonneg (by positivity) (by linarith)
  · have hsum : Summable fun n : ℕ ↦ ((n : ℝ) ^ (1 + s))⁻¹ :=
      Real.summable_nat_rpow_inv.2 (by linarith)
    calc ∑ p ∈ D, x p ≤ ∑ p ∈ D, 2 * ((p : ℝ) ^ (1 + s))⁻¹ := by
          refine sum_le_sum fun p hp ↦ ?_
          have := hp2 p hp
          have h0 : (0 : ℝ) < p := by linarith
          simp only [hx]
          rw [Real.rpow_add h0, Real.rpow_one, mul_inv, div_eq_mul_inv]
          have : (0 : ℝ) < ((p : ℝ) ^ s)⁻¹ := by positivity
          have : (p - 1 : ℝ)⁻¹ ≤ 2 * (p : ℝ)⁻¹ := by
            rw [inv_le_iff_one_le_mul₀ (by linarith)]
            field_simp; linarith
          nlinarith
      _ = 2 * ∑ p ∈ D, ((p : ℝ) ^ (1 + s))⁻¹ := by rw [mul_sum]
      _ ≤ 2 * ∑' n : ℕ, ((n : ℝ) ^ (1 + s))⁻¹ := by
          gcongr
          exact hsum.sum_le_tsum _ (fun n _ ↦ by positivity)

end MathlibExt.NumberTheory.DuffinSchaeffer.LargeValues
