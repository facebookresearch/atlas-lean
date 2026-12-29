/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorRank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Divisors
import MathlibExt.NumberTheory.EvenPseudoprimeSum.BoxBound

/-!
# Logarithmic weight at the first appearance of a prime

Let `L,T` be Lucas pairs with nonzero second parameters and nonzero discriminants
`D,E`. Assume the parameters of `T` are coprime, and let `g > 0` divide the second
parameter of `L`. At every positive index suppose `U_L(n), U_T(n), W(n)` are nonzero
integers with `g^n W(n) = D U_L(n)^2` and `W(n) ∣ E U_T(n)^2`.

There are real weights `F` and a constant `C` such that `F(n) > 0` gives a prime
dividing `U_L(n)` and no earlier positive-index term. For every positive `n`, the
sum of `F` over the divisors of `n` differs from `log |W(n)|` by at most `C + 2 log n`.
-/

open Finset Real

namespace MetaMathlibExt.Somer

open MathlibExt.NumberTheory.EvenPseudoprimeSum (log_expand)

variable {L : LucasSequenceParams} {S : Finset ℕ}

private noncomputable def weight (L : LucasSequenceParams) (p : ℕ) : ℝ :=
  2 * ((lucasU L (lucasRankOfAppearance L p)).natAbs.factorization p : ℝ) * log p

private noncomputable def first (L : LucasSequenceParams) (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ (lucasU L n).natAbs.primeFactors with p ∉ S ∧ lucasRankOfAppearance L p = n, weight L p

private lemma first_pos {n : ℕ} (h : 0 < first L S n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lucasU L n ∧
      ∀ m : ℕ, 0 < m → m < n → ¬ (p : ℤ) ∣ lucasU L m := by
  unfold first at h
  obtain ⟨p, hp, _⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  obtain ⟨hmem, _, hr⟩ := mem_filter.mp hp
  refine ⟨p, Nat.prime_of_mem_primeFactors hmem, Int.natCast_dvd.mpr
    (Nat.dvd_of_mem_primeFactors hmem), fun m hm hmn hd ↦ ?_⟩
  exact hmn.not_ge (hr ▸ lucasRankOfAppearance_le_of_dvd L hm hd)

private lemma sum_first (hu : ∀ n : ℕ, 0 < n → lucasU L n ≠ 0)
    (hq : ∀ p : ℕ, p.Prime → p ∉ S → ¬ (p : ℤ) ∣ L.q)
    {n : ℕ} (hn : 0 < n) {P : Finset ℕ} (hP : (lucasU L n).natAbs.primeFactors ⊆ P) :
    ∑ d ∈ n.divisors, first L S d =
      ∑ p ∈ P, if p ∈ (lucasU L n).natAbs.primeFactors ∧ p ∉ S then weight L p else 0 := by
  let R := P.filter fun p ↦ p ∈ (lucasU L n).natAbs.primeFactors ∧ p ∉ S
  have hiff (p : ℕ) (hp : p.Prime) (hs : p ∉ S) {j : ℕ} (hj : 0 < j) :
      p ∈ (lucasU L j).natAbs.primeFactors ↔ lucasRankOfAppearance L p ∣ j := by
    have hcop := Int.isCoprime_iff_gcd_eq_one.mp
      ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr (hq p hp hs))
    simpa [Nat.mem_primeFactors, hp, Int.natAbs_ne_zero.mpr (hu j hj), Int.natCast_dvd] using
      (lucasRankOfAppearance_properties L).1 p j hp.pos hj hcop
  have hmap (p : ℕ) (h : p ∈ R) : lucasRankOfAppearance L p ∈ n.divisors := by
    obtain ⟨_, hd, hs⟩ := mem_filter.mp h
    exact Nat.mem_divisors.mpr ⟨(hiff p (Nat.prime_of_mem_primeFactors hd) hs hn).mp hd, hn.ne'⟩
  rw [← sum_filter, ← sum_fiberwise_of_maps_to hmap (weight L)]
  refine sum_congr rfl fun d hd ↦ ?_
  unfold first
  apply sum_congr _ fun _ _ ↦ rfl
  ext p
  simp only [R, mem_filter]
  have hd0 := Nat.pos_of_mem_divisors hd
  constructor
  · rintro ⟨hp, hs, hr⟩
    have hmem := (hiff p (Nat.prime_of_mem_primeFactors hp) hs hn).mpr
      (hr.symm ▸ Nat.dvd_of_mem_divisors hd)
    exact ⟨⟨hP hmem, hmem, hs⟩, hr⟩
  · rintro ⟨⟨_, hp, hs⟩, hr⟩
    exact ⟨(hiff p (Nat.prime_of_mem_primeFactors hp) hs hd0).mpr (dvd_of_eq hr), hs, hr⟩

private lemma exponent_identity {g n p : ℕ} {w D u : ℤ}
    (hg : 0 < g) (hw : w ≠ 0) (hD : D ≠ 0) (hu : u ≠ 0)
    (he : (g : ℤ) ^ n * w = D * u ^ 2) (hpg : ¬ p ∣ g) (hpd : ¬ p ∣ D.natAbs) :
    w.natAbs.factorization p = 2 * u.natAbs.factorization p := by
  have hf := congrArg (fun x : ℤ ↦ x.natAbs.factorization p) he
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hf
  rw [Nat.factorization_mul (pow_ne_zero _ hg.ne') (Int.natAbs_ne_zero.mpr hw),
    Nat.factorization_mul (Int.natAbs_ne_zero.mpr hD) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hu)),
    Nat.factorization_pow, Nat.factorization_pow, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd hpg,
    Nat.factorization_eq_zero_of_not_dvd hpd] at hf
  simpa [smul_eq_mul] using hf

private noncomputable def exceptional (T : LucasSequenceParams) (p : ℕ) : ℕ :=
  (T.p ^ 2 - 4 * T.q).natAbs.factorization p + 2 * ((lucasU T 12).natAbs.factorization p +
    (lucasU T (lucasRankOfAppearance T p)).natAbs.factorization p)

private lemma exponent_le {T : LucasSequenceParams} (ht : ∀ j : ℕ, 0 < j → lucasU T j ≠ 0)
    (hcop : Int.gcd T.p T.q = 1) (he : T.p ^ 2 - 4 * T.q ≠ 0)
    {w : ℤ} (hw : w ≠ 0) {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : w ∣ (T.p ^ 2 - 4 * T.q) * lucasU T n ^ 2) :
    w.natAbs.factorization p ≤ exceptional T p + 2 * n.factorization p := by
  have ht' := Int.natAbs_ne_zero.mpr (ht n hn)
  have he' := Int.natAbs_ne_zero.mpr he
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_mul, Int.natAbs_pow] at hd'
  have hf := (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr hw)
    (mul_ne_zero he' (pow_ne_zero _ ht'))).mpr hd' p
  rw [Nat.factorization_mul he' (pow_ne_zero _ ht'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hf
  have h := exponent_bound ht hcop hp hn
  unfold exceptional
  omega

/-- Let `L,T` have nonzero second parameters and nonzero discriminants `D,E`, with
the parameters of `T` coprime. Let `g` be a positive divisor of the second parameter
of `L`. At positive indices assume both Lucas sequences and the integer sequence `W`
are nonzero, `g^n W(n) = D U_L(n)^2`, and `W(n) ∣ E U_T(n)^2`. There exist real
weights `F` and a real constant `C` such that whenever `F(n) > 0`, some prime divides
`U_L(n)` but no earlier positive-index term. At every positive `n`, the divisor sum
of `F` approximates `log |W(n)|` with absolute error at most `C + 2 log n`. -/
public theorem first_appearance_sum {T : LucasSequenceParams} {g : ℕ} {W : ℕ → ℤ}
    (hg : 0 < g) (hgq : (g : ℤ) ∣ L.q) (hcop : Int.gcd T.p T.q = 1)
    (hD : L.p ^ 2 - 4 * L.q ≠ 0) (hE : T.p ^ 2 - 4 * T.q ≠ 0)
    (hw : ∀ n : ℕ, 0 < n → lucasU L n ≠ 0 ∧ lucasU T n ≠ 0 ∧ W n ≠ 0 ∧
      (g : ℤ) ^ n * W n = (L.p ^ 2 - 4 * L.q) * lucasU L n ^ 2 ∧
      W n ∣ (T.p ^ 2 - 4 * T.q) * lucasU T n ^ 2) :
    ∃ (F : ℕ → ℝ) (C : ℝ), (∀ n : ℕ, 0 < F n →
      ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lucasU L n ∧
        ∀ m : ℕ, 0 < m → m < n → ¬ (p : ℤ) ∣ lucasU L m) ∧
      ∀ n : ℕ, 0 < n → |log (W n).natAbs - ∑ d ∈ n.divisors, F d| ≤ C + 2 * log n := by
  let D := L.p ^ 2 - 4 * L.q
  let B := insert 2 (L.q.natAbs.primeFactors ∪ D.natAbs.primeFactors)
  have hq (p : ℕ) (hp : p.Prime) (hb : p ∉ B) : ¬ (p : ℤ) ∣ L.q := fun hd ↦
    hb (mem_insert_of_mem (mem_union_left _ (Nat.mem_primeFactors.mpr
      ⟨hp, Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr L.q_ne_zero⟩)))
  have hu (j : ℕ) (hj : 0 < j) := (hw j hj).1
  have ht (j : ℕ) (hj : 0 < j) := (hw j hj).2.1
  let cost (p : ℕ) := (exceptional T p : ℝ) * log p
  refine ⟨first L B, ∑ p ∈ B, cost p, fun _ ↦ first_pos, fun n hn ↦ ?_⟩
  obtain ⟨hun, _, hwn, heq, hd⟩ := hw n hn
  let P := (W n).natAbs.primeFactors ∪ (lucasU L n).natAbs.primeFactors ∪ n.primeFactors ∪ B
  have hP : (lucasU L n).natAbs.primeFactors ⊆ P := by unfold P; grind
  have hwP : (W n).natAbs.primeFactors ⊆ P := by unfold P; grind
  have hnP : n.primeFactors ⊆ P := by unfold P; grind
  have hBP : B ⊆ P := by unfold P; grind
  have prime (p : ℕ) (h : p ∈ P) : p.Prime := by
    simp only [P, B, mem_union, mem_insert] at h
    rcases h with (((h | h) | h) | (rfl | h | h)) <;>
      first | exact Nat.prime_two | exact Nat.prime_of_mem_primeFactors h
  have hc : ∑ p ∈ B, cost p = ∑ p ∈ P, if p ∈ B then cost p else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hBP]
  rw [sum_first hu hq hn hP, log_expand hwP, log_expand hnP, hc,
    ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hPp ↦ ?_)
  have hp := prime p hPp
  have hl := log_natCast_nonneg p
  by_cases hb : p ∈ B
  · have hle := exponent_le ht hcop hE hwn hp hn hd
    have hle' : ((W n).natAbs.factorization p : ℝ) ≤ exceptional T p +
        2 * (n.factorization p : ℝ) := by exact_mod_cast hle
    simp only [hb, not_true_eq_false, and_false, ite_false, sub_zero, ite_true, cost,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hl)]
    linarith only [mul_le_mul_of_nonneg_right hle' hl]
  have hq' := hq p hp hb
  have hpg : ¬ p ∣ g := fun h ↦ hq' (Int.natCast_dvd.mpr (h.trans (Int.natCast_dvd.mp hgq)))
  have hpd : ¬ p ∣ D.natAbs := fun h ↦ hb (mem_insert_of_mem (mem_union_right _
    (Nat.mem_primeFactors.mpr ⟨hp, h, Int.natAbs_ne_zero.mpr hD⟩)))
  have hp2 : p ≠ 2 := fun h ↦ hb (mem_insert.mpr (Or.inl h))
  rw [exponent_identity hg hwn hD hun heq hpg hpd, Nat.cast_mul, Nat.cast_ofNat]
  simp only [hb, ite_false, not_false_eq_true, and_true]
  by_cases hd' : p ∣ (lucasU L n).natAbs
  · have hmem := Nat.mem_primeFactors.mpr ⟨hp, hd', Int.natAbs_ne_zero.mpr hun⟩
    simp only [hmem, ite_true, weight, abs_le]
    obtain ⟨hk, hk'⟩ := odd_rank_bound hu hp hp2 hq' hn hd'
    have hlo := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hk) hl
    have hhi := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hk') hl
    rw [Nat.cast_add] at hhi
    constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (n.factorization p)) hl]
  · have hmem : p ∉ (lucasU L n).natAbs.primeFactors := mt Nat.dvd_of_mem_primeFactors hd'
    simp only [hmem, ite_false, Nat.factorization_eq_zero_of_not_dvd hd', Nat.cast_zero, mul_zero,
      zero_mul, sub_zero, abs_zero, zero_add]
    positivity

end MetaMathlibExt.Somer
