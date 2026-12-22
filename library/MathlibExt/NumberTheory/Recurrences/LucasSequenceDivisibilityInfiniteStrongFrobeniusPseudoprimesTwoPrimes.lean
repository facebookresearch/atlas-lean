/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.PrimitiveDivisor
public import MathlibExt.NumberTheory.Recurrences.LucasDiscriminantGcd
public import MathlibExt.NumberTheory.Recurrences.LucasParityDivisibility
public import MathlibExt.NumberTheory.Recurrences.LucasRecurrenceShift
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
public import MathlibExt.NumberTheory.Recurrences.DegenerateLucasParameters
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceFirstKind
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceModThree
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceModTwo
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceNegation
public import MathlibExt.NumberTheory.Recurrences.NondegenerateLucasPair
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityGcdLucasUTwoMulDivPEqOne
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsEulerLucasPseudoprime
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityStrongOddRank
public import MathlibExt.NumberTheory.Recurrences.LucasOddMultipleDivisibility
public import MathlibExt.NumberTheory.Recurrences.LucasDiscriminantCoprimality
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUCompositeOfDiscrPos
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsStrongLucasPseudoprime
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsStrongLucasPseudoprimeNatAbsLucasU
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasPseudoprimeNatAbsLucasUTwoMulDiv
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceProperties
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUPseudoprimeCandidatesJacobiSym
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUTwoMulDivIsLucasPseudoprimeOfQEqOneOrNegOne
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceEqLcmAndIsSuperPseudoprimeIff

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.Recurrences.LucasCompanionSquare

/-! # Infinitely many strong Lucas and Frobenius pseudoprimes with two prime factors

* `MetaMathlibExt.infinite_strong_frobenius_pseudoprimes_two_primes`
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private lemma parameter_bounds (L : LucasSequenceParams)
    (hL : IsNondegenerateLucasPair L.p L.q) (hQ : L.q = 1 ∨ L.q = -1) :
    3 ≤ L.p ^ 2 - 2 * L.q := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
    ((L.p : ℂ) ^ 2 - 4 * L.q) (by decide : 0 < 2)
  let a : ℂ := (L.p + w) / 2
  let b : ℂ := (L.p - w) / 2
  have hs : a + b = L.p := by dsimp [a, b]; ring
  have hm : a * b = L.q := by dsimp [a, b]; linear_combination -hw / 4
  have hb : b ≠ 0 := by
    intro h
    rw [h, mul_zero] at hm
    exact L.q_ne_zero (by exact_mod_cast hm.symm)
  have hp0 : L.p ≠ 0 := by
    intro hp
    rw [hp, Int.cast_zero] at hs
    have hab : a = -b := by linear_combination hs
    apply hL.2 a b (by rw [hp]; simpa using hs) hm
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨2, by decide, ?_⟩
    rw [hab, neg_div, div_self hb]
    norm_num
  rcases hQ with hq | hq
  · rw [hq] at hm ⊢
    have ha2 : a ^ 2 - (L.p : ℂ) * a + 1 = 0 := by
      linear_combination a * hs - hm
    have hratio : a / b = a ^ 2 := by
      apply (div_eq_iff hb).2
      linear_combination -a * hm
    by_contra! hsmall
    have hsq : 0 ≤ L.p ^ 2 := sq_nonneg _
    have hl : -2 ≤ L.p := by nlinarith
    have hh : L.p ≤ 2 := by nlinarith
    have hf : (a / b) ^ 6 = 1 := by
      rw [hratio]
      interval_cases h : L.p
      · norm_num [h] at ha2
        have he : a = -1 := by
          apply eq_of_sub_eq_zero
          have hz : (a - (-1)) ^ 2 = 0 := by linear_combination ha2
          exact eq_zero_of_pow_eq_zero hz
        norm_num [he]
      · norm_num [h] at ha2
        have he : a ^ 3 = 1 := by linear_combination (a - 1) * ha2
        rw [show (a ^ 2) ^ 6 = (a ^ 3) ^ 4 by ring, he, one_pow]
      · exact (hp0 rfl).elim
      · norm_num [h] at ha2
        have he : a ^ 3 = -1 := by linear_combination (a + 1) * ha2
        rw [show (a ^ 2) ^ 6 = (a ^ 3) ^ 4 by ring, he]
        norm_num
      · norm_num [h] at ha2
        have he : a = 1 := by
          apply eq_of_sub_eq_zero
          have hz : (a - 1) ^ 2 = 0 := by linear_combination ha2
          exact eq_zero_of_pow_eq_zero hz
        norm_num [he]
    exact hL.2 a b hs (by rw [hq]; simpa using hm)
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, hf⟩)
  · rw [hq]
    nlinarith [sq_pos_of_ne_zero hp0]

-- Two consecutive squares would give integers a and b with b - 1 < a < b.
private lemma no_consecutive_squares {w x y : ℤ} (hw : 0 < w) (hx : 2 ≤ x) (hy : 0 ≤ y)
    (h₁ : x ^ 2 = 2 * w ^ 2 - 1) (h₂ : y ^ 2 = 2 * (x ^ 2) ^ 2 - 1) : False := by
  let a := y * (2 * x ^ 2 + 1)
  let b := 4 * x ^ 3 * w
  have ha : 0 ≤ a := by positivity
  have hb : 0 < b := by positivity
  have hid : a ^ 2 - b ^ 2 = -2 * x ^ 4 - 4 * x ^ 2 - 1 := by
    dsimp [a, b]
    linear_combination (2 * x ^ 2 + 1) ^ 2 * h₂ + 8 * x ^ 6 * h₁
  have hab : a < b := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ha hb.le), sq_nonneg (x ^ 2),
      sq_nonneg x]
  have hwx : x ≤ 2 * w := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < x + 2 * w by omega), sq_nonneg w]
  have hxb : 2 * x ^ 4 ≤ b := by
    dsimp [b]
    nlinarith [mul_nonneg (sub_nonneg.mpr hwx) (show 0 ≤ x ^ 3 by positivity)]
  have hx4 : 4 * x ^ 2 ≤ x ^ 4 := by
    have hxs : 4 ≤ x ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hxs) (sq_nonneg x)]
  have hle : a ≤ b - 1 := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ b - 1 + a by omega),
    show 4 ≤ x ^ 2 by nlinarith]

private def dyadicTrace (L : LucasSequenceParams) (k : ℕ) : ℤ := lucasV L (2 ^ (k + 1))

private lemma dyadicTrace_zero (L : LucasSequenceParams) :
    dyadicTrace L 0 = L.p ^ 2 - 2 * L.q := by
  simp [dyadicTrace, lucasV_add_two, lucasV_one, lucasV_zero]
  ring

private lemma dyadicTrace_succ (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1) (k : ℕ) :
    dyadicTrace L (k + 1) = dyadicTrace L k ^ 2 - 2 := by
  rw [dyadicTrace, pow_succ', lucasV_two_mul]
  have h : L.q ^ (2 ^ (k + 1) : ℕ) = 1 := by
    rcases hQ with h | h
    · simp [h]
    · rw [h]
      exact (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)) :
        Even ((2 : ℕ) ^ (k + 1))).neg_one_pow
  rw [h]
  simp [dyadicTrace]

private lemma dyadicTrace_ge (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    (hP : 3 ≤ L.p ^ 2 - 2 * L.q) (k : ℕ) : 3 ≤ dyadicTrace L k := by
  induction k with
  | zero => rwa [dyadicTrace_zero]
  | succ k ih =>
    rw [dyadicTrace_succ L hQ]
    nlinarith

private lemma dyadicTrace_mod_three (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    (k : ℕ) (hk : 2 ≤ k) : dyadicTrace L k ≡ -1 [ZMOD 3] := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero =>
    rw [Nat.add_zero, dyadicTrace_succ L hQ 1, dyadicTrace_succ L hQ 0]
    let z := dyadicTrace L 0
    change (z ^ 2 - 2) ^ 2 - 2 ≡ -1 [ZMOD 3]
    have hz : z ≡ 0 [ZMOD 3] ∨ z ≡ 1 [ZMOD 3] ∨ z ≡ 2 [ZMOD 3] := by
      simp only [Int.ModEq]
      omega
    rcases hz with hz | hz | hz <;>
      have hh := (((hz.pow 2).sub (Int.ModEq.refl 2)).pow 2).sub (Int.ModEq.refl 2) <;>
      exact hh.trans (by decide)
  | succ j ih =>
    rw [Nat.add_succ, dyadicTrace_succ L hQ]
    exact ((ih.pow 2).sub (Int.ModEq.refl 2)).trans (by decide)

private lemma odd_trace_congruence (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    (hp : Odd L.p) (k : ℕ) : dyadicTrace L k ≡ -1 [ZMOD (2 : ℤ) ^ (k + 2)] := by
  induction k with
  | zero =>
    obtain ⟨j, hj⟩ := hp
    rw [dyadicTrace_zero, Int.modEq_iff_dvd]
    rcases hQ with h | h <;> rw [hj, h] <;> norm_num
    · exact ⟨-j * (j + 1), by ring⟩
    · exact ⟨-j * (j + 1) - 1, by ring⟩
  | succ k ih =>
    rw [dyadicTrace_succ L hQ, Int.modEq_iff_dvd, pow_succ]
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp ih
    refine ⟨-c * (1 + (2 : ℤ) ^ (k + 1) * c), ?_⟩
    rw [show dyadicTrace L k = -1 - 2 ^ (k + 2) * c by linarith, pow_succ (2 : ℤ) (k + 1)]
    ring

private lemma even_trace_congruence (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    (hp : Even L.p) (k : ℕ) :
    ∃ w : ℤ, Odd w ∧ dyadicTrace L k = 2 * w ∧
      (0 < k → w ≡ 1 [ZMOD (2 : ℤ) ^ (k + 2)]) := by
  induction k with
  | zero =>
    obtain ⟨j, hj⟩ := hp
    refine ⟨2 * j ^ 2 - L.q, ?_, ?_, by omega⟩
    · rcases hQ with h | h
      · exact ⟨j ^ 2 - 1, by rw [h]; ring⟩
      · exact ⟨j ^ 2, by rw [h]; ring⟩
    · rw [dyadicTrace_zero, hj]; ring
  | succ k ih =>
    obtain ⟨w, ho, he, hc⟩ := ih
    refine ⟨2 * w ^ 2 - 1, ⟨w ^ 2 - 1, by ring⟩, ?_, fun _ ↦ ?_⟩
    · rw [dyadicTrace_succ L hQ, he]; ring
    · rw [Int.modEq_iff_dvd, pow_succ]
      obtain rfl | hk := Nat.eq_zero_or_pos k
      · obtain ⟨j, rfl⟩ := ho
        norm_num
        exact ⟨-j * (j + 1), by ring⟩
      · obtain ⟨j, hj⟩ := Int.modEq_iff_dvd.mp (hc hk)
        exact ⟨j * (1 + w), by linear_combination (1 + w) * hj * 2⟩

-- For even P the odd part follows w ↦ 2w² - 1. For odd P the whole trace follows
-- v ↦ v² - 2 and lies strictly between consecutive squares.
private lemma odd_part_data (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    (hP : 3 ≤ L.p ^ 2 - 2 * L.q) (K : ℕ) (hK : 2 ≤ K) :
    ∃ k ≥ K, ∃ A : ℤ, ∃ ε : ℤ,
      1 < A ∧ Odd A ∧ (¬ IsSquare A) ∧ A ∣ dyadicTrace L k ∧ (ε = 1 ∨ ε = -1) ∧
        A ≡ ε [ZMOD (2 : ℤ) ^ (k + 2)] ∧ A ≡ ε [ZMOD 3] := by
  rcases Int.even_or_odd L.p with he | ho
  · obtain ⟨w, hw, hew, hcw⟩ := even_trace_congruence L hQ he K
    obtain ⟨v, hv, hev, hcv⟩ := even_trace_congruence L hQ he (K + 1)
    obtain ⟨u, _, heu, _⟩ := even_trace_congruence L hQ he (K - 1)
    have hb (k : ℕ) (a : ℤ) (ha : dyadicTrace L k = 2 * a) : 1 < a := by
      have := dyadicTrace_ge L hQ hP k
      omega
    have hmod (k : ℕ) (hk : 2 ≤ k) (a : ℤ) (ha : dyadicTrace L k = 2 * a) :
        a ≡ 1 [ZMOD 3] := by
      have hh := dyadicTrace_mod_three L hQ k hk
      rw [ha, Int.ModEq] at hh
      change a % 3 = 1 % 3
      omega
    by_cases hws : IsSquare w
    · refine ⟨K + 1, by omega, v, 1, hb _ _ hev, hv, ?_, ⟨2, by linarith⟩,
        Or.inl rfl, hcv (by omega), hmod _ (by omega) _ hev⟩
      intro hvs
      obtain ⟨x, hx, hxw⟩ : ∃ x : ℤ, 0 ≤ x ∧ w = x ^ 2 := by
        obtain ⟨z, hz⟩ := hws
        exact ⟨|z|, abs_nonneg z, by simpa [sq_abs, pow_two] using hz⟩
      obtain ⟨y, hy, hyv⟩ : ∃ y : ℤ, 0 ≤ y ∧ v = y ^ 2 := by
        obtain ⟨z, hz⟩ := hvs
        exact ⟨|z|, abs_nonneg z, by simpa [sq_abs, pow_two] using hz⟩
      have hwrec := dyadicTrace_succ L hQ (K - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ K), hew, heu] at hwrec
      have hvrec := dyadicTrace_succ L hQ K
      rw [hev, hew] at hvrec
      have hxl : 2 ≤ x := by
        have hwgt := hb _ _ hew
        by_contra! h
        interval_cases x <;> norm_num at hxw <;> omega
      exact no_consecutive_squares (w := u) (by have := hb _ _ heu; omega) hxl hy
        (by nlinarith) (by rw [← hxw, ← hyv]; nlinarith)
    · exact ⟨K, le_rfl, w, 1, hb _ _ hew, hw, hws, ⟨2, by linarith⟩, Or.inl rfl,
        hcw (by omega), hmod _ hK _ hew⟩
  · let A := dyadicTrace L K
    have hc := odd_trace_congruence L hQ ho K
    have hd : 2 ∣ (2 : ℤ) ^ (K + 2) := ⟨2 ^ (K + 1), by rw [pow_succ']⟩
    have hodd : Odd A := by
      have hh := hc.of_dvd hd
      change A % 2 = (-1 : ℤ) % 2 at hh
      exact ⟨A / 2, by omega⟩
    refine ⟨K, le_rfl, A, -1, by have := dyadicTrace_ge L hQ hP K; omega,
      hodd, ?_, dvd_rfl, Or.inr rfl, hc, dyadicTrace_mod_three L hQ K hK⟩
    intro hs
    obtain ⟨z, hz⟩ := hs
    let w := dyadicTrace L (K - 1)
    have hw : 3 ≤ w := dyadicTrace_ge L hQ hP _
    have he := dyadicTrace_succ L hQ (K - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ K)] at he
    change A = w ^ 2 - 2 at he
    have heq : |z| ^ 2 = w ^ 2 - 2 := by rw [sq_abs, pow_two, ← hz, he]
    have hzlt : |z| < w := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ |z| + w by omega)]
    have hle : |z| ≤ w - 1 := by omega
    have hzn := abs_nonneg z
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ w - 1 + |z| by omega)]

private lemma unit_q_gcd (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1) (a : ℤ) :
    Int.gcd a L.q = 1 := by
  rcases hQ with h | h <;> simp [h]

private lemma unit_q_pow (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1) {n : ℕ}
    (hn : Even n) : L.q ^ n = 1 := by
  rcases hQ with h | h
  · simp [h]
  · rw [h]
    exact hn.neg_one_pow

private lemma lucasV_triple_of_unit_pow (L : LucasSequenceParams) (n : ℕ)
    (h : L.q ^ n = 1) : lucasV L (n * 3) = lucasV L n * (lucasV L n ^ 2 - 3) := by
  have he := two_mul_lucasV_add L (2 * n) n
  rw [show 2 * n + n = n * 3 by omega, lucasV_two_mul, lucasU_two_mul_eq_lucasU_mul_lucasV,
    h] at he
  have hs := lucasV_sq_eq L n
  rw [h] at hs
  have hh : 2 * lucasV L (n * 3) = 2 * (lucasV L n * (lucasV L n ^ 2 - 3)) := by
    linear_combination he - lucasV L n * hs
  omega

private lemma rank_dvd_iff (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    (p : ℤ) ∣ lucasU L n ↔ lucasRankOfAppearance L p ∣ n :=
  (lucasRankOfAppearance_properties L).1 p n hp hn (unit_q_gcd L hQ p)

private lemma companion_rank (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    {p n : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (hn : 0 < n) (he : Even n)
    (hV : (p : ℤ) ∣ lucasV L n) :
    lucasRankOfAppearance L p ∣ 2 * n ∧ ¬ lucasRankOfAppearance L p ∣ n ∧
      ¬ (p : ℤ) ∣ L.p ^ 2 - 4 * L.q := by
  have h₄ : ¬ (p : ℤ) ∣ 4 := by
    intro hd
    have hNat : p ∣ (4 : ℕ) := by exact_mod_cast hd
    have h₂ : p ∣ (2 : ℕ) :=
      ((hp.dvd_mul).mp (show p ∣ 2 * 2 from hNat)).elim id id
    exact hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h₂)
  have hs := lucasV_sq_eq L n
  rw [unit_q_pow L hQ he, mul_one] at hs
  have hx : ¬ (p : ℤ) ∣ (L.p ^ 2 - 4 * L.q) * lucasU L n ^ 2 := by
    intro h
    apply h₄
    have hh := dvd_sub (dvd_pow hV (by decide : 2 ≠ 0)) h
    rwa [hs, add_sub_cancel_left] at hh
  refine ⟨(rank_dvd_iff L hQ hp.pos (by omega)).mp ?_, ?_, fun h ↦
    hx (dvd_mul_of_dvd_left h _)⟩
  · rw [lucasU_two_mul_eq_lucasU_mul_lucasV]
    exact dvd_mul_of_dvd_right hV _
  · intro hd
    exact hx (dvd_mul_of_dvd_right
      (dvd_pow ((rank_dvd_iff L hQ hp.pos hn).mpr hd) (by decide : 2 ≠ 0)) _)

private lemma rank_of_dyadic_companion (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    {p k : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (hV : (p : ℤ) ∣ dyadicTrace L k) :
    lucasRankOfAppearance L p = 2 ^ (k + 2) ∧ ¬ (p : ℤ) ∣ L.p ^ 2 - 4 * L.q := by
  have hn : 0 < (2 : ℕ) ^ (k + 1) := by positivity
  have he : Even ((2 : ℕ) ^ (k + 1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  obtain ⟨hd, hnd, hD⟩ := companion_rank L hQ hp hp₂ hn he hV
  rw [← pow_succ'] at hd
  obtain ⟨e, he, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  refine ⟨?_, hD⟩
  have hge : ¬ e ≤ k + 1 := fun h ↦ hnd (hr.symm ▸ pow_dvd_pow 2 h)
  rw [hr, show e = k + 2 by omega]

private lemma prime_of_tripled_companion (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    {k : ℕ} (hk : 2 ≤ k) (hV : 3 ≤ dyadicTrace L k) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ dyadicTrace L k ∧
      (p : ℤ) ∣ lucasV L (2 ^ (k + 1) * 3) ∧
        lucasRankOfAppearance L p = 2 ^ (k + 2) * 3 ∧ ¬ (p : ℤ) ∣ L.p ^ 2 - 4 * L.q := by
  let V := dyadicTrace L k
  let B := V ^ 2 - 3
  have hB : 2 < B := by dsimp [B, V]; nlinarith
  have h3 : ¬ (3 : ℤ) ∣ B := by
    have hc := ((dyadicTrace_mod_three L hQ k hk).pow 2).sub (Int.ModEq.refl 3)
    change B ≡ (-1 : ℤ) ^ 2 - 3 [ZMOD 3] at hc
    change B % 3 = _ at hc
    rw [Int.dvd_iff_emod_eq_zero]
    norm_num at hc
    omega
  have hodd : ∃ C : ℤ, 1 < C ∧ Odd C ∧ C ∣ B := by
    rcases Int.even_or_odd V with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨B, by omega, ⟨2 * j ^ 2 - 2, ?_⟩, dvd_rfl⟩
      dsimp [B]
      rw [hj]
      ring
    · let C := 2 * j ^ 2 + 2 * j - 1
      have he : B = 2 * C := by dsimp [B, C]; rw [hj]; ring
      exact ⟨C, by omega, ⟨j ^ 2 + j - 1, by dsimp [C]; ring⟩, ⟨2, by linarith⟩⟩
  obtain ⟨C, hc, hcOdd, hcB⟩ := hodd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := C.toNat) (by omega)
  have hpC : (p : ℤ) ∣ C := by
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ C)] using Int.natCast_dvd_natCast.mpr hpd
  have hp₂ : p ≠ 2 := by
    rintro rfl
    exact (Int.not_even_iff_odd.mpr hcOdd) (even_iff_two_dvd.mpr hpC)
  have hpB := dvd_trans hpC hcB
  have hpV : ¬ (p : ℤ) ∣ V := by
    intro hd
    have hpd : (p : ℤ) ∣ 3 := by
      have hh := dvd_sub (dvd_pow hd (by decide : 2 ≠ 0)) hpB
      simpa [B] using hh
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by exact_mod_cast hpd)
    exact h3 (by simpa [hp3] using hpB)
  let m : ℕ := 2 ^ (k + 1)
  have hm : 0 < m := by dsimp [m]; positivity
  have hmEven : Even m := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have hpV₃ : (p : ℤ) ∣ lucasV L (m * 3) := by
    rw [lucasV_triple_of_unit_pow L m (unit_q_pow L hQ hmEven)]
    exact dvd_mul_of_dvd_right hpB _
  obtain ⟨hd, hnd, hD⟩ := companion_rank L hQ hp hp₂ (by omega)
    (hmEven.mul_right 3) hpV₃
  refine ⟨p, hp, hp₂, hpV, hpV₃, ?_, hD⟩
  change lucasRankOfAppearance L p ∣ 2 * (2 ^ (k + 1) * 3) at hd
  rw [← mul_assoc, ← pow_succ'] at hd
  obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hd
  obtain ⟨e, he, hae⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  have heq : e = k + 2 := by
    by_contra h
    apply hnd
    rw [← hab, hae]
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 (by omega)) hb
  rw [← hab, hae, heq]
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hb with h | h
  · exfalso
    rw [h, mul_one] at hab
    have hU : (p : ℤ) ∣ lucasU L (2 * m) := by
      apply (rank_dvd_iff L hQ hp.pos (by omega)).mpr
      rw [← hab, hae, heq]
      change 2 ^ (k + 2) ∣ 2 * 2 ^ (k + 1)
      rw [pow_succ']
    rw [lucasU_two_mul_eq_lucasU_mul_lucasV] at hU
    have hprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hU₀ := (hprime.dvd_mul.mp hU).resolve_right hpV
    apply hnd
    exact (rank_dvd_iff L hQ hp.pos (by omega)).mp
      (dvd_trans hU₀ ((lucasU_dvd_and_lucasV_dvd_of_dvd L m _ (dvd_mul_right _ _)).1))
  · rw [h]

private lemma prime_coprime_int {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    IsCoprime (p : ℤ) a := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  change p.Coprime a.natAbs
  apply (hp.coprime_iff_not_dvd).mpr
  simpa only [Int.natCast_dvd, Int.natAbs_natCast] using ha

private lemma rank_congruence (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) :
    (p : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) p [ZMOD lucasRankOfAppearance L p] := by
  have hq : ¬ (p : ℤ) ∣ L.q := by
    intro hd
    have h : p ∣ Int.gcd (p : ℤ) L.q := Int.dvd_gcd dvd_rfl hd
    rw [unit_q_gcd L hQ, Nat.dvd_one] at h
    exact hp.ne_one h
  exact (lucasRankOfAppearance_properties L).2.2.2.2.2.2.2.2.2
    (unit_q_gcd L hQ L.p) p hp hp₂ hq

private lemma sign_pow {e : ℕ} (he : Odd e) {s : ℤ} (hs : s = 1 ∨ s = -1) : s ^ e = s := by
  rcases hs with rfl | rfl
  · exact one_pow e
  · exact he.neg_one_pow

private lemma mod_three_odd_pow (a : ℤ) {e : ℕ} (he : Odd e) :
    a ^ e ≡ a [ZMOD 3] := by
  have ha : a ≡ 0 [ZMOD 3] ∨ a ≡ 1 [ZMOD 3] ∨ a ≡ -1 [ZMOD 3] := by
    simp only [Int.ModEq]
    omega
  rcases ha with h | h | h
  · exact (show a ^ e ≡ 0 [ZMOD 3] by simpa only [zero_pow he.pos.ne'] using h.pow e).trans h.symm
  · exact (show a ^ e ≡ 1 [ZMOD 3] by simpa only [one_pow] using h.pow e).trans h.symm
  · exact (show a ^ e ≡ -1 [ZMOD 3] by simpa only [he.neg_one_pow] using h.pow e).trans h.symm

private lemma prime_ge_of_rank_congruence (L : LucasSequenceParams) {p r : ℕ} (hp : p.Prime)
    (hD : ¬ (p : ℤ) ∣ L.p ^ 2 - 4 * L.q)
    (hr : (p : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) p [ZMOD r]) : r ≤ p + 1 := by
  have hs := jacobiSym.eq_one_or_neg_one
    (Int.isCoprime_iff_gcd_eq_one.mp (prime_coprime_int hp hD).symm)
  have hd := Int.modEq_iff_dvd.mp hr.symm
  have hp' := hp.two_le
  rcases hs with hs | hs <;> rw [hs] at hd
  · have : r ∣ p - 1 := by
      apply Int.natCast_dvd_natCast.mp
      simpa only [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] using hd
    exact (Nat.le_of_dvd (by omega) this).trans (by omega)
  · have : r ∣ p + 1 := by
      rw [sub_neg_eq_add] at hd
      exact_mod_cast hd
    exact Nat.le_of_dvd (by omega) this

private lemma product_is_strong_and_frobenius (L : LucasSequenceParams)
    (hL : IsNondegenerateLucasPair L.p L.q) (hQ : L.q = 1 ∨ L.q = -1)
    {p q k t : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp₂ : p ≠ 2) (hq₂ : q ≠ 2)
    (ht : Odd t) (hpD : ¬ (p : ℤ) ∣ L.p ^ 2 - 4 * L.q)
    (hqD : ¬ (q : ℤ) ∣ L.p ^ 2 - 4 * L.q)
    (hpr : 2 < lucasRankOfAppearance L p) (hqr : 2 < lucasRankOfAppearance L q)
    (hpV : (p : ℤ) ∣ lucasV L (2 ^ (k + 1) * t))
    (hqV : (q : ℤ) ∣ lucasV L (2 ^ (k + 1) * t))
    (hpc : (p : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) p [ZMOD (2 : ℤ) ^ (k + 2) * t])
    (hqc : (q : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) q [ZMOD (2 : ℤ) ^ (k + 2) * t]) :
    IsStrongLucasPseudoprime L (p * q) ∧ IsLucasFrobeniusPseudoprime L (p * q) := by
  let D := L.p ^ 2 - 4 * L.q
  have hpp : ¬ (p : ℤ) ∣ L.p := by
    intro hd
    have hr := (rank_dvd_iff L hQ hp.pos (by decide : 0 < 2)).mp
      (by rwa [lucasU_two])
    have := Nat.le_of_dvd (by decide : 0 < 2) hr
    omega
  have hqp : ¬ (q : ℤ) ∣ L.p := by
    intro hd
    have hr := (rank_dvd_iff L hQ hq.pos (by decide : 0 < 2)).mp
      (by rwa [lucasU_two])
    have := Nat.le_of_dvd (by decide : 0 < 2) hr
    omega
  have hND : IsCoprime ((p * q : ℕ) : ℤ) D := by
    rw [Nat.cast_mul]
    exact (prime_coprime_int hp hpD).mul_left (prime_coprime_int hq hqD)
  have hNP : IsCoprime ((p * q : ℕ) : ℤ) L.p := by
    rw [Nat.cast_mul]
    exact (prime_coprime_int hp hpp).mul_left (prime_coprime_int hq hqp)
  have hNQ := Int.isCoprime_iff_gcd_eq_one.mpr (unit_q_gcd L hQ (p * q : ℕ))
  have hN : 1 < p * q := one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le
  have hε := jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp hND.symm)
  have hj : 0 < ((p * q : ℕ) : ℤ) - jacobiSym D (p * q) := by
    rcases hε with h | h <;> rw [h] <;> omega
  have hmod : (2 ^ (k + 2) * t : ℕ) ∣ lucasPseudoprimeIndex L (p * q) := by
    have hc := hpc.mul hqc
    rw [← jacobiSym.mul_right' _ hp.ne_zero hq.ne_zero, ← Nat.cast_mul] at hc
    have hd := Int.modEq_iff_dvd.mp hc.symm
    change (2 : ℤ) ^ (k + 2) * t ∣ ((p * q : ℕ) : ℤ) - jacobiSym D (p * q) at hd
    rw [lucasPseudoprimeIndex]
    exact_mod_cast (show ((2 ^ (k + 2) * t : ℕ) : ℤ) ∣
      (↑(((p * q : ℕ) : ℤ) - jacobiSym D (p * q)).toNat : ℤ) from by
        rw [Int.toNat_of_nonneg hj.le]
        push_cast
        exact hd)
  obtain ⟨u, hu⟩ := hmod
  have hu₀ : u ≠ 0 := by
    intro he
    rw [he, mul_zero, lucasPseudoprimeIndex] at hu
    change (((p * q : ℕ) : ℤ) - jacobiSym D (p * q)).toNat = 0 at hu
    omega
  obtain ⟨s, d, hd, hud⟩ := Nat.exists_eq_two_pow_mul_odd hu₀
  have hV : ((p * q : ℕ) : ℤ) ∣ lucasV L (2 ^ (k + 1) * t) := by
    rw [Nat.cast_mul]
    have hcop := hp.coprime_iff_not_dvd.mpr fun h ↦ hpq
      ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
    exact (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop)).mul_dvd hpV hqV
  have hVd : ((p * q : ℕ) : ℤ) ∣ lucasV L (2 ^ (k + 1) * (t * d)) := by
    rw [← mul_assoc]
    exact hV.trans ((lucasU_dvd_and_lucasV_dvd_of_dvd L _ _ (dvd_mul_right _ _)).2
      (by rwa [Nat.mul_div_cancel_left _ (Nat.mul_pos (by positivity) ht.pos)]))
  have hStrong : IsStrongLucasPseudoprime L (p * q) := by
    refine ⟨(hp.odd_of_ne_two hp₂).mul (hq.odd_of_ne_two hq₂), hN,
      Nat.not_prime_mul hp.ne_one hq.ne_one, Int.isCoprime_iff_gcd_eq_one.mp (hNQ.mul_right hND),
      k + 2 + s, t * d, ht.mul hd, ?_, Or.inr ⟨k + 1, by omega, hVd⟩⟩
    rw [hu, hud, pow_add]
    ring
  exact ⟨hStrong, isLucasFrobeniusPseudoprime_of_isStrongLucasPseudoprime L hL hQ _
    (Int.isCoprime_iff_gcd_eq_one.mp (hNP.mul_right hND)) hStrong⟩

private lemma pair_of_companion_factors (L : LucasSequenceParams)
    (hQ : L.q = 1 ∨ L.q = -1) {k : ℕ} (hk : 2 ≤ k) (hV : 3 ≤ dyadicTrace L k)
    {A ε : ℤ} (hA : 1 < A) (hodd : Odd A) (hsq : ¬ IsSquare A) (hAV : A ∣ dyadicTrace L k)
    (hε : ε = 1 ∨ ε = -1) (hε₂ : A ≡ ε [ZMOD (2 : ℤ) ^ (k + 2)])
    (hε₃ : A ≡ ε [ZMOD 3]) :
    ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ≠ 2 ∧ q ≠ 2 ∧ Odd t ∧
      ¬ (p : ℤ) ∣ L.p ^ 2 - 4 * L.q ∧ ¬ (q : ℤ) ∣ L.p ^ 2 - 4 * L.q ∧
      lucasRankOfAppearance L p = 2 ^ (k + 2) ∧
      2 ^ (k + 2) ≤ lucasRankOfAppearance L q ∧
      (p : ℤ) ∣ lucasV L (2 ^ (k + 1) * t) ∧ (q : ℤ) ∣ lucasV L (2 ^ (k + 1) * t) ∧
      (p : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) p [ZMOD (2 : ℤ) ^ (k + 2) * t] ∧
      (q : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) q [ZMOD (2 : ℤ) ^ (k + 2) * t] := by
  let D := L.p ^ 2 - 4 * L.q
  obtain ⟨p, hp, hpA⟩ := Nat.exists_prime_and_dvd (n := A.toNat) (by omega)
  have cast_dvd {q : ℕ} (hqA : q ∣ A.toNat) : (q : ℤ) ∣ A := by
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ A)] using Int.natCast_dvd_natCast.mpr hqA
  have ne_two {q : ℕ} (hqA : q ∣ A.toNat) : q ≠ 2 := by
    rintro rfl
    exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (cast_dvd hqA))
  have hp₂ := ne_two hpA
  have hpV := (cast_dvd hpA).trans hAV
  obtain ⟨hpr, hpD⟩ := rank_of_dyadic_companion L hQ hp hp₂ hpV
  have hpc : (p : ℤ) ≡ jacobiSym D p [ZMOD (2 : ℤ) ^ (k + 2)] := by
    simpa [hpr] using rank_congruence L hQ hp hp₂
  by_cases h : ∃ q : ℕ, q.Prime ∧ q ∣ A.toNat ∧ q ≠ p
  · obtain ⟨q, hq, hqA, hqp⟩ := h
    have hq₂ := ne_two hqA
    have hqV := (cast_dvd hqA).trans hAV
    obtain ⟨hqr, hqD⟩ := rank_of_dyadic_companion L hQ hq hq₂ hqV
    exact ⟨p, q, 1, hp, hq, hqp.symm, hp₂, hq₂, odd_one, hpD, hqD, hpr, hqr.ge,
      by simpa [dyadicTrace] using hpV, by simpa [dyadicTrace] using hqV,
      by simpa using hpc, by simpa [hqr] using rank_congruence L hQ hq hq₂⟩
  · -- The sole prime factor occurs to an odd power, so it inherits the sign modulo 3.
    let e := A.toNat.primeFactorsList.length
    have hpow : A.toNat = p ^ e :=
      Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun {_} hq hqA ↦
        by_contra fun hqp ↦ h ⟨_, hq, hqA, hqp⟩)
    have hAp : A = (p : ℤ) ^ e := by
      have hc := congrArg (fun n : ℕ ↦ (n : ℤ)) hpow
      simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ A), Nat.cast_pow] using hc
    have he : Odd e := by
      rcases Nat.even_or_odd e with ⟨j, hj⟩ | hj
      · exact (hsq ⟨(p : ℤ) ^ j, by rw [hAp, hj, pow_add]⟩).elim
      · exact hj
    have hj := jacobiSym.eq_one_or_neg_one
      (Int.isCoprime_iff_gcd_eq_one.mp (prime_coprime_int hp hpD).symm)
    have hsign : jacobiSym D p = ε := by
      have hm := (hpc.pow e)
      rw [sign_pow he hj, ← hAp] at hm
      have heq := hm.symm.trans hε₂
      have hfour : (4 : ℤ) ∣ (2 : ℤ) ^ (k + 2) := by
        rw [show (4 : ℤ) = 2 ^ 2 by decide]
        exact pow_dvd_pow _ (by omega)
      have hh := heq.of_dvd hfour
      rcases hj with h₁ | h₁ <;> rcases hε with h₂ | h₂ <;>
        rw [h₁, h₂] at hh ⊢ <;> norm_num [Int.ModEq] at hh
    have hp₃ : (p : ℤ) ≡ jacobiSym D p [ZMOD 3] := by
      rw [hsign]
      exact (mod_three_odd_pow (p : ℤ) he).symm.trans (by simpa only [hAp] using hε₃)
    have hpc' : (p : ℤ) ≡ jacobiSym D p [ZMOD (2 : ℤ) ^ (k + 2) * 3] := by
      rw [Int.modEq_iff_dvd] at hpc hp₃ ⊢
      exact ((show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow_left).mul_dvd hpc hp₃
    obtain ⟨q, hq, hq₂, hqV₀, hqV, hqr, hqD⟩ := prime_of_tripled_companion L hQ hk hV
    have hpV₃ : (p : ℤ) ∣ lucasV L (2 ^ (k + 1) * 3) := by
      have hm : Even ((2 : ℕ) ^ (k + 1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
      rw [lucasV_triple_of_unit_pow L _ (unit_q_pow L hQ hm)]
      exact dvd_mul_of_dvd_left hpV _
    refine ⟨p, q, 3, hp, hq, fun h ↦ hqV₀ (by simpa [h] using hpV), hp₂, hq₂, by decide, hpD, hqD,
      hpr, ?_, hpV₃, hqV, by simpa using hpc', ?_⟩
    · rw [hqr]
      omega
    · simpa [hqr] using rank_congruence L hQ hq hq₂

end Helpers

/-- **Rotkiewicz: strong Lucas and Frobenius pseudoprimes with two prime factors.** Let $P$ and
$Q$ be integers forming a nondegenerate Lucas pair with $Q = \pm 1$. Then infinitely many
products $N = p_1 p_2$ of two distinct odd primes $p_1$ and $p_2$ are both strong Lucas
pseudoprimes and Frobenius pseudoprimes with parameters $P$ and $Q$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 4.5 (`integers-2025-A107-thm-4-5`). -/
public theorem infinite_strong_frobenius_pseudoprimes_two_primes
    (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q) (hQ : L.q = 1 ∨ L.q = -1) :
    {N : ℕ | (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ Odd p₁ ∧ Odd p₂ ∧ N = p₁ * p₂) ∧
      IsStrongLucasPseudoprime L N ∧ IsLucasFrobeniusPseudoprime L N}.Infinite
    := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  let K := B + 2
  have hP := parameter_bounds L hL hQ
  obtain ⟨k, hk, A, ε, hA, ho, hsq, hAV, hε, hε₂, hε₃⟩ :=
    odd_part_data L hQ hP K (by dsimp [K]; omega)
  obtain ⟨p, q, t, hp, hq, hpq, hp₂, hq₂, ht, hpD, hqD, hpr, hqr, hpV, hqV, hpc, hqc⟩ :=
    pair_of_companion_factors L hQ (by dsimp [K] at hk; omega)
      (dyadicTrace_ge L hQ hP k) hA ho hsq hAV hε hε₂ hε₃
  have hpow : k + 2 < (2 : ℕ) ^ (k + 2) := Nat.lt_two_pow_self
  have hlt : B < p := by
    have hc := rank_congruence L hQ hp hp₂
    rw [hpr] at hc
    have hc' := prime_ge_of_rank_congruence L hp hpD hc
    dsimp [K] at hk
    omega
  refine ⟨p * q, ⟨⟨p, q, hp, hq, hpq, hp.odd_of_ne_two hp₂, hq.odd_of_ne_two hq₂, rfl⟩,
    product_is_strong_and_frobenius L hL hQ hp hq hpq hp₂ hq₂ ht hpD hqD
      (by omega) (by omega) hpV hqV hpc hqc⟩, ?_⟩
  exact hlt.trans_le (Nat.le_mul_of_pos_right _ hq.pos)

end

end MetaMathlibExt
