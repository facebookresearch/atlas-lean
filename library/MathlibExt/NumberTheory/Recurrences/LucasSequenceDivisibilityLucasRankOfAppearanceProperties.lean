/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityStrongOddRank
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import MathlibExt.NumberTheory.Recurrences.LucasRecurrenceShift
import MathlibExt.NumberTheory.Recurrences.LucasOddMultipleDivisibility
import Mathlib.Data.ZMod.Units

/-! # Properties of the rank of appearance in Lucas sequences

This module proves the ten rank-of-appearance properties of Lucas sequences. Finite recurrence
orbits establish existence of ranks, and Cassini's identity gives the divisibility criterion.
Binet formulas and Frobenius compute the prime indices. A companion-matrix congruence gives
odd-prime-power growth; divisibility gives the gcd, lcm and congruence conclusions.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 2.4 (`integers-2025-A107-thm-2-4`).
-/

namespace MetaMathlibExt


private theorem rank_exists (L : LucasSequenceParams) (m : ℕ) (hm : 0 < m)
    (hcop : Int.gcd m L.q = 1) :
    ∃ n, 0 < n ∧ (m : ℤ) ∣ lucasU L n := by
  let : NeZero m := ⟨hm.ne'⟩
  have hQ : IsUnit (L.q : ZMod m) :=
    (ZMod.isUnit_intCast_iff_isCoprime _ _).2
      (Int.isCoprime_iff_gcd_eq_one.mpr hcop)
  let f : ZMod m × ZMod m → ZMod m × ZMod m :=
    fun z => (z.2, L.p * z.2 - L.q * z.1)
  have hf : Function.Injective f := by
    intro x y h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change x.2 = y.2 at h₁
    change (L.p : ZMod m) * x.2 - L.q * x.1 = L.p * y.2 - L.q * y.1 at h₂
    apply Prod.ext
    · apply hQ.mul_left_cancel
      linear_combination (L.p : ZMod m) * h₁ - h₂
    · exact h₁
  have hi (n : ℕ) : f^[n] (0, 1) =
      ((lucasU L n : ZMod m), (lucasU L (n + 1) : ZMod m)) := by
    induction n with
    | zero => simp [lucasU]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      apply Prod.ext
      · rfl
      · simp [f, lucasU_add_two]
  let n := (Fintype.card (ZMod m × ZMod m)).factorial
  have hfix : f^[n] (0, 1) = (0, 1) :=
    congrFun (Function.injective_iff_iterate_factorial_card_eq_id.mp hf) (0, 1)
  refine ⟨n, Nat.factorial_pos _, ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  exact congrArg Prod.fst ((hi n).symm.trans hfix)
private theorem rank_criterion (L : LucasSequenceParams) (m : ℕ) (hm : 0 < m)
    (hcop : Int.gcd m L.q = 1) :
    0 < lucasRankOfAppearance L m ∧
      ∀ n : ℕ, (m : ℤ) ∣ lucasU L n ↔ lucasRankOfAppearance L m ∣ n := by
  obtain ⟨hr, hd⟩ := lucasRankOfAppearance_spec L (rank_exists L m hm hcop)
  let r := lucasRankOfAppearance L m
  have hQ : IsUnit (L.q : ZMod m) :=
    (ZMod.isUnit_intCast_iff_isCoprime _ _).2
      (Int.isCoprime_iff_gcd_eq_one.mpr hcop)
  have hR : IsUnit (lucasU L (r + 1) : ZMod m) := by
    have hc := congrArg (fun z : ℤ => (z : ZMod m)) (lucasU_cassini L r)
    have hz : (lucasU L r : ZMod m) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, hz, zero_mul, sub_zero] at hc
    rw [← isUnit_pow_succ_iff (n := 1), hc]
    exact hQ.pow r
  have hperiod : Function.Periodic (fun n => (m : ℤ) ∣ lucasU L n) r := by
    intro n
    apply propext
    change (m : ℤ) ∣ lucasU L (n + r) ↔ (m : ℤ) ∣ lucasU L n
    have hshift := (ZMod.intCast_eq_intCast_iff _ _ m).mpr
      (lucas_recurrence_add_modEq_of_dvd_lucasU L (lucasU L) (lucasU_add_two L)
        r m hd n)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hshift, Int.cast_mul,
      hR.mul_right_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨hr, fun n => ?_⟩
  rw [← hperiod.map_mod_nat n]
  constructor
  · intro h
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hne
    have hb := lucasRankOfAppearance_le_of_dvd L (Nat.pos_of_ne_zero hne) h
    exact (Nat.not_le_of_lt (Nat.mod_lt n hr)) hb
  · intro h
    rw [Nat.mod_eq_zero_of_dvd h]
    simp [lucasU_zero]
private theorem rank_prime_discriminant (L : LucasSequenceParams) (p : ℕ) (hp : p.Prime)
    (hD : (p : ℤ) ∣ L.p ^ 2 - 4 * L.q) (hQ : ¬ (p : ℤ) ∣ L.q) :
    lucasRankOfAppearance L p = p := by
  let : Fact p.Prime := ⟨hp⟩
  have hD0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hD
  by_cases hp2 : p = 2
  · subst p
    have hP : (2 : ℤ) ∣ L.p := by
      have hs : (L.p : ZMod 2) ^ 2 = 0 := by
        simpa only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat,
          show (4 : ZMod 2) = 0 from rfl, zero_mul, sub_zero] using hD0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (eq_zero_of_pow_eq_zero hs)
    have hd : (2 : ℤ) ∣ lucasU L 2 := by simpa only [lucasU, mul_one, mul_zero, sub_zero] using hP
    obtain ⟨hr, hUr⟩ := lucasRankOfAppearance_spec L ⟨2, by omega, hd⟩
    have hb := lucasRankOfAppearance_le_of_dvd L (by omega : 0 < 2) hd
    have hne : lucasRankOfAppearance L 2 ≠ 1 := by
      intro h
      rw [h, lucasU_one] at hUr
      norm_num at hUr
    have h1 : 1 ≤ lucasRankOfAppearance L 2 := hr
    have h2 : 2 ≤ lucasRankOfAppearance L 2 := lt_of_le_of_ne h1 (Ne.symm hne)
    exact Nat.le_antisymm hb h2
  · have htwo : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hz)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    let a : ZMod p := L.p / 2
    have hs : a + a = L.p := by dsimp [a]; field_simp; ring
    have hm : a * a = L.q := by
      have hdis : (L.p : ZMod p) ^ 2 = 4 * L.q := by
        simpa only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat,
          sub_eq_zero] using hD0
      dsimp [a]
      field_simp
      linear_combination hdis
    have ha : a ≠ 0 := by
      intro hz
      have hzQ : (L.q : ZMod p) = 0 := by rw [← hm, hz, zero_mul]
      exact hQ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzQ)
    have hu (n : ℕ) : (lucasU L n : ZMod p) = (n : ZMod p) * a ^ (n - 1) :=
      ((lucas_binet_formulas_of_field L a a hs hm).2 rfl n).1
    have hd : (p : ℤ) ∣ lucasU L p := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [hu, ZMod.natCast_self, zero_mul]
    obtain ⟨hr, hUr⟩ := lucasRankOfAppearance_spec L ⟨p, hp.pos, hd⟩
    have hb := lucasRankOfAppearance_le_of_dvd L hp.pos hd
    have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hUr
    rw [hu] at hcast
    have hn : p ∣ lucasRankOfAppearance L p := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      exact (mul_eq_zero.mp hcast).resolve_right (pow_ne_zero _ ha)
    exact Nat.le_antisymm hb (Nat.le_of_dvd hr hn)
private theorem prime_q_exclusion (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (p : ℕ) (hp : p.Prime) (hQ : (p : ℤ) ∣ L.q) (n : ℕ) (hn : 1 ≤ n) :
    ¬ (p : ℤ) ∣ lucasU L n := by
  let : Fact p.Prime := ⟨hp⟩
  have hQ0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hQ
  have hP : (L.p : ZMod p) ≠ 0 := by
    have hc : IsCoprime (L.p : ZMod p) (L.q : ZMod p) :=
      (Int.isCoprime_iff_gcd_eq_one.mpr hcop).intCast
    rw [hQ0, isCoprime_zero_right] at hc
    exact hc.ne_zero
  have hu (k : ℕ) : (lucasU L (k + 1) : ZMod p) = (L.p : ZMod p) ^ k := by
    induction k with
    | zero => simp [lucasU_one]
    | succ k ih =>
      rw [lucasU_add_two]
      push_cast
      rw [hQ0, zero_mul, sub_zero, ih, pow_succ']
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  intro hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  rw [hu] at hz
  exact pow_ne_zero _ hP hz
private theorem rank_divides (L : LucasSequenceParams) (r s : ℕ) (hr : 0 < r)
    (hs : 0 < s) (hcop : Int.gcd ((r * s : ℕ) : ℤ) L.q = 1) (hd : r ∣ s) :
    lucasRankOfAppearance L r ∣ lucasRankOfAppearance L s := by
  have hc : IsCoprime ((r : ℤ) * s) L.q := by
    simpa only [Nat.cast_mul] using Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hcr := Int.isCoprime_iff_gcd_eq_one.mp hc.of_mul_left_left
  have hcs := Int.isCoprime_iff_gcd_eq_one.mp hc.of_mul_left_right
  obtain ⟨_, hdS⟩ := lucasRankOfAppearance_spec L (rank_exists L s hs hcs)
  exact ((rank_criterion L r hr hcr).2 _).mp
    (dvd_trans (by exact_mod_cast hd) hdS)
private theorem rank_product (L : LucasSequenceParams) (r s : ℕ) (hr : 0 < r)
    (hs : 0 < s) (hrs : Nat.gcd r s = 1)
    (hcop : Int.gcd ((r * s : ℕ) : ℤ) L.q = 1) :
    lucasRankOfAppearance L (r * s) =
      Nat.lcm (lucasRankOfAppearance L r) (lucasRankOfAppearance L s) := by
  have hc : IsCoprime ((r : ℤ) * s) L.q := by
    simpa only [Nat.cast_mul] using Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hcr := Int.isCoprime_iff_gcd_eq_one.mp hc.of_mul_left_left
  have hcs := Int.isCoprime_iff_gcd_eq_one.mp hc.of_mul_left_right
  have hrc := rank_criterion L r hr hcr
  have hsc := rank_criterion L s hs hcs
  have hpc := rank_criterion L (r * s) (Nat.mul_pos hr hs) hcop
  have hRS : IsCoprime (r : ℤ) (s : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hrs)
  apply Nat.dvd_antisymm
  · apply (hpc.2 _).mp
    rw [Nat.cast_mul]
    exact hRS.mul_dvd ((hrc.2 _).mpr (Nat.dvd_lcm_left _ _))
      ((hsc.2 _).mpr (Nat.dvd_lcm_right _ _))
  · have hd := (hpc.2 _).mpr (dvd_refl _)
    apply Nat.lcm_dvd
    · apply (hrc.2 _).mp
      exact dvd_trans (by exact_mod_cast Nat.dvd_mul_right r s) hd
    · apply (hsc.2 _).mp
      exact dvd_trans (by exact_mod_cast Nat.dvd_mul_left s r) hd
private theorem prime_indices (L : LucasSequenceParams) (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hQ : ¬ (p : ℤ) ∣ L.q) (hD : ¬ (p : ℤ) ∣ L.p ^ 2 - 4 * L.q) :
    (p : ℤ) ∣ lucasU L ((p : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) p).toNat ∧
      ((p : ℤ) ∣ lucasU L (((p : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) p).toNat / 2) ↔
        jacobiSym L.q p = 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let ι := algebraMap (ZMod p) K
  let D := L.p ^ 2 - 4 * L.q
  let δ := jacobiSym D p
  let ε := jacobiSym L.q p
  have hQ0 : (L.q : ZMod p) ≠ 0 :=
    fun hz => hQ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
  have hD0 : (D : ZMod p) ≠ 0 :=
    fun hz => hD ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
  have hδ : δ = 1 ∨ δ = -1 := by
    simpa only [jacobiSym.legendreSym.to_jacobiSym] using legendreSym.eq_one_or_neg_one p hD0
  have hε : ε = 1 ∨ ε = -1 := by
    simpa only [jacobiSym.legendreSym.to_jacobiSym] using legendreSym.eq_one_or_neg_one p hQ0
  have htwo : (2 : K) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := by
      exact_mod_cast (CharP.intCast_eq_zero_iff K p 2).mp (by simpa using hz)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hcard (z : ℤ) : (z : K) ^ p = z := by
    rw [← map_intCast ι z, ← map_pow, ZMod.pow_card]
  have heuler (z : ℤ) : (z : K) ^ (p / 2) = (jacobiSym z p : K) := by
    rw [← map_intCast ι z, ← map_pow, ← legendreSym.eq_pow,
      jacobiSym.legendreSym.to_jacobiSym, map_intCast]
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (D : K) (by omega : 0 < 2)
  have hw0 : w ≠ 0 := by
    intro hz
    have hzD : (D : K) = 0 := by rw [← hw, hz, zero_pow (by omega : 2 ≠ 0)]
    exact hD ((CharP.intCast_eq_zero_iff K p D).mp hzD)
  have hodd := hp.odd_of_ne_two hp2
  have hpe : p = 2 * (p / 2) + 1 := by have := Nat.odd_iff.mp hodd; omega
  have hwp : w ^ p = (δ : K) * w := by
    calc
      w ^ p = w ^ (2 * (p / 2) + 1) := congrArg (fun n : ℕ => w ^ n) hpe
      _ = (δ : K) * w := by rw [pow_succ, pow_mul, hw, heuler]
  let a : K := (L.p + w) / 2
  let b : K := (L.p - w) / 2
  have hs : a + b = L.p := by dsimp [a, b]; field_simp; ring
  have hm : a * b = L.q := by
    have hdis : w ^ 2 = (L.p : K) ^ 2 - 4 * L.q := by
      rw [hw]; dsimp [D]; push_cast; rfl
    dsimp [a, b]
    field_simp
    linear_combination -hdis
  have hab : a - b = w := by dsimp [a, b]; field_simp; ring
  have hne : a ≠ b := by intro hz; exact hw0 (by rw [← hab, hz, sub_self])
  have hQK : (L.q : K) ≠ 0 :=
    fun hz => hQ ((CharP.intCast_eq_zero_iff K p L.q).mp hz)
  have ha : a ≠ 0 := fun hz => hQK (by rw [← hm, hz, zero_mul])
  have hap : a ^ p = (L.p + (δ : K) * w) / 2 := by
    have h2p : (2 : K) ^ p = 2 := by simpa using hcard 2
    dsimp [a]
    rw [div_pow, add_pow_char, hcard, hwp, h2p]
  let k := ((p : ℤ) - δ).toNat / 2
  have hkey : b ^ k = (ε : K) * a ^ k := by
    rcases hδ with hd | hd
    · have hk : k = p / 2 := by dsimp [k]; rw [hd]; omega
      have hA : a ^ k * a ^ k = 1 := by
        apply (mul_left_inj' ha).mp
        rw [← pow_add, ← pow_succ,
          show k + k + 1 = p by omega, hap, hd]
        simp only [Int.cast_one, one_mul, a, one_mul]
      have hB : a ^ k * b ^ k = (ε : K) := by rw [← mul_pow, hm, hk, heuler]
      apply (mul_left_inj' (pow_ne_zero k ha)).mp
      linear_combination hB - (ε : K) * hA
    · have hk : k = p / 2 + 1 := by dsimp [k]; rw [hd]; omega
      have hA : a ^ k * a ^ k = L.q := by
        rw [← pow_add, show k + k = p + 1 by omega, pow_succ, hap, hd]
        simpa [a, b, mul_comm, sub_eq_add_neg] using hm
      have hB : a ^ k * b ^ k = (ε : K) * L.q := by
        rw [← mul_pow, hm, hk, pow_succ, heuler]
      apply (mul_left_inj' (pow_ne_zero k ha)).mp
      linear_combination hB - (ε : K) * hA
  have hu (n : ℕ) : (p : ℤ) ∣ lucasU L n ↔ a ^ n = b ^ n := by
    rw [← CharP.intCast_eq_zero_iff K p,
      ((lucas_binet_formulas_of_field L a b hs hm).1 hne n).1]
    simp only [div_eq_zero_iff, sub_eq_zero, hne, or_false]
  have hi : ((p : ℤ) - δ).toNat = k + k := by
    rcases hδ with hd | hd <;> dsimp [k] <;> rw [hd] <;> omega
  have hεsq : (ε : K) ^ 2 = 1 := by rcases hε with he | he <;> simp [he]
  refine ⟨?_, ?_⟩
  · rw [hu, hi, pow_add, pow_add, hkey]
    linear_combination -(a ^ k * a ^ k) * hεsq
  · change (p : ℤ) ∣ lucasU L k ↔ ε = 1
    rw [hu, hkey]
    constructor
    · intro heq
      have he : (ε : K) = 1 := by
        apply (mul_left_inj' (pow_ne_zero k ha)).mp
        simpa only [one_mul] using heq.symm
      rcases hε with he' | he'
      · exact he'
      · exfalso
        have hz : (2 : K) = 0 := by rw [he'] at he; linear_combination -he
        exact htwo hz
    · intro he
      simp [he]
private theorem lucas_coprime_q (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (n : ℕ) : IsCoprime (lucasU L (n + 1)) L.q := by
  have hPQ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  induction n with
  | zero => simpa only [Nat.zero_add, lucasU_one] using (isCoprime_one_left : IsCoprime (1 : ℤ) L.q)
  | succ n ih =>
    rw [lucasU_add_two]
    simpa only [mul_neg, sub_eq_add_neg] using
      (hPQ.mul_left ih).add_mul_left_left (-lucasU L n)
private theorem lucas_strong_gcd (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    (Int.gcd (lucasU L r) (lucasU L s) : ℤ) = |lucasU L (Nat.gcd r s)| := by
  let d := Int.gcd (lucasU L r) (lucasU L s)
  let g := Nat.gcd r s
  have hg : 0 < g := Nat.gcd_pos_of_pos_right r hs
  have hUrQ : IsCoprime (lucasU L r) L.q := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hr.ne'
    exact lucas_coprime_q L hcop n
  have hdQ : IsCoprime (d : ℤ) L.q :=
    hUrQ.of_isCoprime_of_dvd_left (Int.gcd_dvd_left _ _)
  have hleft : (lucasU L g).natAbs ∣ d := Nat.dvd_gcd
    (Int.natAbs_dvd_natAbs.mpr (lucasU_dvd_and_lucasV_dvd_of_dvd L g r
      (Nat.gcd_dvd_left r s)).1)
    (Int.natAbs_dvd_natAbs.mpr (lucasU_dvd_and_lucasV_dvd_of_dvd L g s
      (Nat.gcd_dvd_right r s)).1)
  have hright : d ∣ (lucasU L g).natAbs := by
    obtain hd0 | hdpos := Nat.eq_zero_or_pos d
    · have hQunit : IsUnit L.q :=
        isCoprime_zero_left.mp (by simpa only [hd0, Nat.cast_zero] using hdQ)
      have hzero : lucasU L r = 0 ∧ lucasU L s = 0 := Int.gcd_eq_zero_iff.mp hd0
      have hUg : lucasU L g = 0 := by
        by_contra hne
        let m := (lucasU L g).natAbs + 1
        have hm : 0 < m := Nat.succ_pos _
        have hmQ : IsCoprime (m : ℤ) L.q :=
          (isCoprime_zero_left.mpr hQunit).of_isCoprime_of_dvd_left (dvd_zero _)
        have hc := rank_criterion L m hm (Int.isCoprime_iff_gcd_eq_one.mp hmQ)
        have hrd := (hc.2 r).mp (by rw [hzero.1]; exact dvd_zero _)
        have hsd := (hc.2 s).mp (by rw [hzero.2]; exact dvd_zero _)
        have hdiv : m ∣ (lucasU L g).natAbs :=
          Int.natCast_dvd.mp ((hc.2 g).mpr (Nat.dvd_gcd hrd hsd))
        have hb := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdiv
        dsimp [m] at hb
        omega
      simp only [hUg, Int.natAbs_zero, dvd_zero]
    · have hc := rank_criterion L d hdpos (Int.isCoprime_iff_gcd_eq_one.mp hdQ)
      have hrd := (hc.2 r).mp (Int.gcd_dvd_left _ _)
      have hsd := (hc.2 s).mp (Int.gcd_dvd_right _ _)
      exact Int.natCast_dvd.mp ((hc.2 g).mpr (Nat.dvd_gcd hrd hsd))
  have heq := Nat.dvd_antisymm hright hleft
  simpa only [Int.natCast_natAbs] using congrArg (fun n : ℕ => (n : ℤ)) heq

private theorem nilpotent_prime_power (R : Type*) [Ring R] (x y : R) (p : ℕ)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hxy : Commute x y)
    (hx3 : x ^ 3 = 0) (hx2 : (p : R) * x ^ 2 = 0) :
    (x + y) ^ p = y ^ p + (p : R) * x * y ^ (p - 1) := by
  have hxp : x ^ p = 0 := by
    rw [← Nat.sub_add_cancel hp3, pow_add, hx3, mul_zero]
  rw [hxy.add_pow_prime_eq hp, hxp, zero_add, Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single 1]
  · simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_one_right,
      Nat.div_self hp.pos, Nat.cast_one, mul_one]
    rw [mul_assoc, ← pow_succ']
    congr 2
    omega
  · intro i hi hne
    have hi0 : 0 < i := (Finset.mem_Ioo.mp hi).1
    have hi2 : 2 ≤ i := by omega
    rw [show i - 1 = (i - 2) + 1 by omega, pow_succ']
    calc
      (p : R) * x * y * (x * x ^ (i - 2) * y ^ (p - i - 1) * ↑(p.choose i / p)) =
          ((p : R) * x ^ 2) * (y * x ^ (i - 2) * y ^ (p - i - 1) * ↑(p.choose i / p)) := by
        simp only [mul_assoc]
        rw [← mul_assoc y x, hxy.symm.eq]
        noncomm_ring
      _ = 0 := by rw [hx2, zero_mul]
  · intro hnot
    exact (hnot (Finset.mem_Ioo.mpr ⟨by omega, hp.one_lt⟩)).elim
private def companionMatrix (R : Type*) [CommRing R] (L : LucasSequenceParams) :
    Matrix (Fin 2) (Fin 2) R := !![(L.p : R), -L.q; 1, 0]
private theorem companion_power (R : Type*) [CommRing R] (L : LucasSequenceParams) (n : ℕ) :
    companionMatrix R L ^ n =
      !![(lucasU L (n + 1) : R), -L.q * lucasU L n;
        (lucasU L n : R), (lucasU L (n + 1) : R) - L.p * lucasU L n] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [lucasU]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [companionMatrix, Matrix.mul_apply, Fin.sum_univ_two, lucasU_add_two] <;> ring
private theorem lucas_lift_congruence (L : LucasSequenceParams) (p k r : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) (hd : (p : ℤ) ^ k ∣ lucasU L r) :
    lucasU L (r * p) ≡ (p : ℤ) * lucasU L r * lucasU L (r + 1) ^ (p - 1)
      [ZMOD (p : ℤ) ^ (k + 2)] := by
  let R := ZMod (p ^ (k + 2))
  let σ := Matrix.scalar (Fin 2) (α := R)
  let t : R := lucasU L r
  let c : R := lucasU L (r + 1)
  let B : (Matrix (Fin 2) (Fin 2) R) := !![0, -(L.q : R); 1, -L.p]
  let x : (Matrix (Fin 2) (Fin 2) R) := σ t * B
  let y : (Matrix (Fin 2) (Fin 2) R) := σ c
  have ht3 : t ^ 3 = 0 := by
    have hdiv : (p : ℤ) ^ (k + 2) ∣ lucasU L r ^ 3 :=
      (pow_dvd_pow (p : ℤ) (by omega : k + 2 ≤ k * 3)).trans (by
        simpa only [pow_mul] using pow_dvd_pow_of_dvd hd 3)
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (k + 2))).mpr
      (by simpa only [Nat.cast_pow] using hdiv)
    simpa only [Int.cast_pow] using hz
  have ht2 : (p : R) * t ^ 2 = 0 := by
    have hdiv : (p : ℤ) ^ (k + 2) ∣ (p : ℤ) * lucasU L r ^ 2 := by
      refine (pow_dvd_pow (p : ℤ) (by omega : k + 2 ≤ k * 2 + 1)).trans ?_
      rw [pow_succ']
      exact mul_dvd_mul (dvd_refl _) (by
        simpa only [pow_mul] using pow_dvd_pow_of_dvd hd 2)
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (k + 2))).mpr
      (by simpa only [Nat.cast_pow] using hdiv)
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using hz
  have hxpow (n : ℕ) : x ^ n = σ (t ^ n) * B ^ n := by
    dsimp only [x]
    rw [(Matrix.scalar_commute t (fun _ => Commute.all _ _) B).mul_pow, ← map_pow]
  have hx3 : x ^ 3 = 0 := by rw [hxpow, ht3, map_zero, zero_mul]
  have hx2 : (p : (Matrix (Fin 2) (Fin 2) R)) * x ^ 2 = 0 := by
    rw [hxpow, ← map_natCast σ p, ← mul_assoc, ← map_mul, ht2, map_zero, zero_mul]
  have hxy : Commute x y :=
    (Matrix.scalar_commute c (fun _ => Commute.all _ _) x).symm
  have hdecomp : companionMatrix R L ^ r = x + y := by
    rw [companion_power]
    ext i j
    change _ = (σ t * B) i j + (σ c) i j
    simp only [σ, Matrix.scalar_apply]
    fin_cases i <;> fin_cases j <;>
      simp [B, t, c, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hmat : companionMatrix R L ^ (r * p) =
      y ^ p + (p : (Matrix (Fin 2) (Fin 2) R)) * x * y ^ (p - 1) := by
    rw [pow_mul, hdecomp]
    exact nilpotent_prime_power (Matrix (Fin 2) (Fin 2) R) x y p hp
      (by have := hp.two_le; omega) hxy hx3 hx2
  have hy (n : ℕ) : y ^ n = σ (c ^ n) := by exact (map_pow σ c n).symm
  rw [hy, hy, ← map_natCast σ p] at hmat
  have hz := congrArg (fun A : (Matrix (Fin 2) (Fin 2) R) => A 1 0) hmat
  rw [companion_power] at hz
  change (lucasU L (r * p) : R) =
    (σ (c ^ p)) 1 0 + (σ (p : R) * (σ t * B) * σ (c ^ (p - 1))) 1 0 at hz
  simp only [σ, Matrix.scalar_apply] at hz
  have hz' : (lucasU L (r * p) : R) =
      ((p : ℤ) * lucasU L r * lucasU L (r + 1) ^ (p - 1) : ℤ) := by
    simpa [B, t, c, Matrix.mul_apply, Fin.sum_univ_two] using hz
  simpa only [Nat.cast_pow] using (ZMod.intCast_eq_intCast_iff _ _ (p ^ (k + 2))).mp hz'
private theorem lucas_exact_lift (L : LucasSequenceParams) (p k r : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) (hQ : ¬ (p : ℤ) ∣ L.q) (hk : 1 ≤ k)
    (hd : (p : ℤ) ^ k ∣ lucasU L r) (hnd : ¬ (p : ℤ) ^ (k + 1) ∣ lucasU L r) :
    (p : ℤ) ^ (k + 1) ∣ lucasU L (r * p) ∧
      ¬ (p : ℤ) ^ (k + 2) ∣ lucasU L (r * p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hpZ := Nat.prime_iff_prime_int.mp hp
  have hcop := hpZ.coprime_iff_not_dvd.mpr hQ
  have hQunit : IsUnit (L.q : ZMod p) := (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr hcop
  have hpU : (p : ℤ) ∣ lucasU L r :=
    (by simpa only [pow_one] using pow_dvd_pow (p : ℤ) hk :
      (p : ℤ) ∣ (p : ℤ) ^ k).trans hd
  have hcunit : IsUnit (lucasU L (r + 1) : ZMod p) := by
    have hc := congrArg (fun z : ℤ => (z : ZMod p)) (lucasU_cassini L r)
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpU
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, hz, zero_mul, sub_zero] at hc
    rw [← isUnit_pow_succ_iff (n := 1), hc]
    exact hQunit.pow r
  have hc : ¬ (p : ℤ) ∣ lucasU L (r + 1) :=
    fun h => hcunit.ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
  obtain ⟨z, hz⟩ := hd
  have hnz : ¬ (p : ℤ) ∣ z := by
    rintro ⟨w, hw⟩
    apply hnd
    refine ⟨w, ?_⟩
    rw [hz, hw, pow_succ, mul_assoc]
  have heq : (p : ℤ) * lucasU L r * lucasU L (r + 1) ^ (p - 1) =
      (p : ℤ) ^ (k + 1) * (z * lucasU L (r + 1) ^ (p - 1)) := by
    rw [hz, pow_succ']
    ring
  have hdR : (p : ℤ) ^ (k + 1) ∣
      (p : ℤ) * lucasU L r * lucasU L (r + 1) ^ (p - 1) := ⟨_, heq⟩
  have hnR : ¬ (p : ℤ) ^ (k + 2) ∣
      (p : ℤ) * lucasU L r * lucasU L (r + 1) ^ (p - 1) := by
    intro h
    rw [heq, show k + 2 = (k + 1) + 1 by omega, pow_succ,
      mul_dvd_mul_iff_left (pow_ne_zero _ hpZ.ne_zero)] at h
    exact (hpZ.dvd_mul.mp h).elim hnz (fun hd => hc (hpZ.dvd_of_dvd_pow hd))
  have hmod := lucas_lift_congruence L p k r hp hp2 hk ⟨z, hz⟩
  exact ⟨(hmod.of_dvd (pow_dvd_pow _ (by omega : k + 1 ≤ k + 2))).dvd_iff.mpr hdR,
    fun h => hnR (hmod.dvd_iff.mp h)⟩
private theorem rank_next (L : LucasSequenceParams) (p j : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hQ : ¬ (p : ℤ) ∣ L.q) (hj : 1 ≤ j)
    (hnd : ¬ (p : ℤ) ^ (j + 1) ∣ lucasU L (lucasRankOfAppearance L (p ^ j))) :
    lucasRankOfAppearance L (p ^ (j + 1)) = lucasRankOfAppearance L (p ^ j) * p ∧
      ¬ (p : ℤ) ^ (j + 2) ∣ lucasU L (lucasRankOfAppearance L (p ^ (j + 1))) := by
  have hc := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hQ
  have hcg (n : ℕ) : Int.gcd ((p ^ n : ℕ) : ℤ) L.q = 1 := by
    simpa only [Nat.cast_pow] using Int.isCoprime_iff_gcd_eq_one.mp (hc.pow_left (m := n))
  have hr := rank_criterion L (p ^ j) (pow_pos hp.pos _) (hcg j)
  have hs := rank_criterion L (p ^ (j + 1)) (pow_pos hp.pos _) (hcg (j + 1))
  have hdiv : (p : ℤ) ^ j ∣ lucasU L (lucasRankOfAppearance L (p ^ j)) := by
    simpa only [Nat.cast_pow] using (hr.2 _).mpr (dvd_refl _)
  have hlift := lucas_exact_lift L p j (lucasRankOfAppearance L (p ^ j)) hp hp2 hQ hj hdiv hnd
  have hprev : lucasRankOfAppearance L (p ^ j) ∣ lucasRankOfAppearance L (p ^ (j + 1)) := by
    apply (hr.2 _).mp
    exact dvd_trans (by exact_mod_cast pow_dvd_pow p (by omega : j ≤ j + 1))
      ((hs.2 _).mpr (dvd_refl _))
  have hnext : lucasRankOfAppearance L (p ^ (j + 1)) ∣ lucasRankOfAppearance L (p ^ j) * p := by
    apply (hs.2 _).mp
    simpa only [Nat.cast_pow] using hlift.1
  obtain ⟨a, ha⟩ := hprev
  have had : a ∣ p := by
    rw [ha] at hnext
    exact (Nat.mul_dvd_mul_iff_left hr.1).mp hnext
  have heq : lucasRankOfAppearance L (p ^ (j + 1)) = lucasRankOfAppearance L (p ^ j) * p := by
    rcases hp.eq_one_or_self_of_dvd a had with ha1 | hap
    · have hs_eq : lucasRankOfAppearance L (p ^ (j + 1)) = lucasRankOfAppearance L (p ^ j) := by
        simpa only [ha1, Nat.mul_one] using ha
      exfalso
      apply hnd
      rw [← hs_eq]
      simpa only [Nat.cast_pow] using (hs.2 _).mpr (dvd_refl _)
    · simpa only [hap] using ha
  exact ⟨heq, heq.symm ▸ hlift.2⟩
private theorem rank_prime_power (L : LucasSequenceParams) (p k : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hQ : ¬ (p : ℤ) ∣ L.q)
    (hkRank : lucasRankOfAppearance L (p ^ k) = lucasRankOfAppearance L p)
    (hkNext : lucasRankOfAppearance L (p ^ (k + 1)) ≠ lucasRankOfAppearance L p)
    (j : ℕ) (hj : 1 ≤ j) :
    lucasRankOfAppearance L (p ^ j) = p ^ (j - k) * lucasRankOfAppearance L p := by
  have hpZ := Nat.prime_iff_prime_int.mp hp
  have hc := hpZ.coprime_iff_not_dvd.mpr hQ
  have hcg (n : ℕ) : Int.gcd ((p ^ n : ℕ) : ℤ) L.q = 1 := by
    simpa only [Nat.cast_pow] using Int.isCoprime_iff_gcd_eq_one.mp (hc.pow_left (m := n))
  have hmono (a b : ℕ) (hab : a ≤ b) :
      lucasRankOfAppearance L (p ^ a) ∣ lucasRankOfAppearance L (p ^ b) := by
    apply rank_divides L (p ^ a) (p ^ b) (pow_pos hp.pos _) (pow_pos hp.pos _)
    · simpa only [Nat.cast_mul, Nat.cast_pow] using
        Int.isCoprime_iff_gcd_eq_one.mp ((hc.pow_left (m := a)).mul_left (hc.pow_left (m := b)))
    · exact pow_dvd_pow p hab
  have hk : 1 ≤ k := by
    cases k with
    | zero =>
      have heq : lucasRankOfAppearance L p = 1 := by
        simpa only [pow_zero, lucasRankOfAppearance_one] using hkRank.symm
      have hr := rank_criterion L p hp.pos (Int.isCoprime_iff_gcd_eq_one.mp hc)
      have hdiv := (hr.2 1).mpr (by rw [heq])
      exact (hpZ.not_dvd_one (by simpa only [lucasU_one] using hdiv)).elim
    | succ k => exact Nat.succ_pos k
  have hnd : ¬ (p : ℤ) ^ (k + 1) ∣ lucasU L (lucasRankOfAppearance L (p ^ k)) := by
    intro hd
    have hs := rank_criterion L (p ^ (k + 1)) (pow_pos hp.pos _) (hcg (k + 1))
    have hnext := (hs.2 _).mp (by simpa only [Nat.cast_pow] using hd)
    exact hkNext ((Nat.dvd_antisymm hnext (hmono k (k + 1) (Nat.le_succ k))).trans hkRank)
  have hgrowth (t : ℕ) :
      lucasRankOfAppearance L (p ^ (k + t)) = p ^ t * lucasRankOfAppearance L p ∧
        ¬ (p : ℤ) ^ (k + t + 1) ∣ lucasU L (lucasRankOfAppearance L (p ^ (k + t))) := by
    induction t with
    | zero => simpa only [Nat.add_zero, pow_zero, one_mul] using And.intro hkRank hnd
    | succ t ih =>
      obtain ⟨heq, hnot⟩ := rank_next L p (k + t) hp hp2 hQ (by omega) ih.2
      constructor
      · calc
          lucasRankOfAppearance L (p ^ (k + (t + 1))) =
              lucasRankOfAppearance L (p ^ (k + t)) * p := by
            simpa only [Nat.add_assoc] using heq
          _ = p ^ (t + 1) * lucasRankOfAppearance L p := by rw [ih.1, pow_succ]; ring
      · simpa only [Nat.add_assoc] using hnot
  by_cases hkj : k ≤ j
  · simpa only [show k + (j - k) = j by omega] using (hgrowth (j - k)).1
  · have hforward : lucasRankOfAppearance L p ∣ lucasRankOfAppearance L (p ^ j) := by
      simpa only [pow_one] using hmono 1 j hj
    have hback : lucasRankOfAppearance L (p ^ j) ∣ lucasRankOfAppearance L p :=
      hkRank ▸ hmono j k (by omega)
    simpa only [Nat.sub_eq_zero_of_le (by omega : j ≤ k), pow_zero, one_mul] using
      Nat.dvd_antisymm hback hforward
private theorem prime_divisibility (L : LucasSequenceParams) (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hQ : ¬ (p : ℤ) ∣ L.q) :
    (p : ℤ) ∣ lucasU L ((p : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) p).toNat := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hD : (p : ℤ) ∣ L.p ^ 2 - 4 * L.q
  · have hj : jacobiSym (L.p ^ 2 - 4 * L.q) p = 0 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      exact (legendreSym.eq_zero_iff _ _).mpr
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hD)
    have hc := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hQ
    have hcrit := rank_criterion L p hp.pos (Int.isCoprime_iff_gcd_eq_one.mp hc)
    simpa only [hj, sub_zero, Int.toNat_natCast] using
      (hcrit.2 p).mpr (by rw [rank_prime_discriminant L p hp hD hQ])
  · exact (prime_indices L p hp hp2 hQ hD).1

@[expose] public section

/-- **Properties of the rank of appearance in a Lucas sequence.** Let $U = U(P, Q)$ be the Lucas
sequence with integer parameters $P$ and $Q \ne 0$, let $D = P^2 - 4Q$, let $\rho(m)$ be the rank
of appearance of $m$ in $U$, and write $(a/n)$ for the Jacobi symbol. Let $r$ and $s$ range over
positive integers and $p$ over primes. Then:
(i) if $\gcd(r, Q) = 1$, then $r \mid U_s$ if and only if $\rho(r) \mid s$;
(ii) if $p$ is odd and $p \nmid Q$, then $p \mid U_{p - (D/p)}$;
(iii) if $p \mid D$ and $p \nmid Q$, then $\rho(p) = p$;
(iv) if $p \nmid 2QD$, then $p \mid U_{(p - (D/p))/2}$ if and only if $(Q/p) = 1$;
(v) if $p$ is odd, $p \nmid Q$, and $k \ge 0$ satisfies $\rho(p^k) = \rho(p)$ and
$\rho(p^{k+1}) \ne \rho(p)$, then $\rho(p^j) = p^{\max(j - k, 0)} \rho(p)$ for every $j \ge 1$;
(vi) if $\gcd(rs, Q) = 1$ and $r \mid s$, then $\rho(r) \mid \rho(s)$;
(vii) if $\gcd(P, Q) = 1$, then $\gcd(U_r, U_s) = |U_{\gcd(r, s)}|$;
(viii) if $\gcd(r, s) = 1$ and $\gcd(rs, Q) = 1$, then
$\rho(rs) = \operatorname{lcm}(\rho(r), \rho(s))$;
(ix) if $\gcd(P, Q) = 1$ and $p \mid Q$, then $p \nmid U_n$ for every $n \ge 1$;
(x) if $\gcd(P, Q) = 1$, $p$ is odd and $p \nmid Q$, then $p \equiv (D/p) \pmod{\rho(p)}$.

Part (v) fails for $p = 2$: for $(P, Q) = (1, -1)$ one has $\rho(2) = 3$, $\rho(4) = 6$ and
$\rho(8) = 6 \ne 12$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 2.4 (`integers-2025-A107-thm-2-4`). -/
public theorem lucasRankOfAppearance_properties (L : LucasSequenceParams) :
    (∀ r s : ℕ, 0 < r → 0 < s → Int.gcd r L.q = 1 →
      ((r : ℤ) ∣ lucasU L s ↔ lucasRankOfAppearance L r ∣ s)) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ L.q →
      (p : ℤ) ∣ lucasU L ((p : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) p).toNat) ∧
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ L.p ^ 2 - 4 * L.q → ¬ (p : ℤ) ∣ L.q →
      lucasRankOfAppearance L p = p) ∧
    (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ 2 * L.q * (L.p ^ 2 - 4 * L.q) →
      ((p : ℤ) ∣ lucasU L (((p : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) p).toNat / 2) ↔
        jacobiSym L.q p = 1)) ∧
    (∀ p k : ℕ, p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ L.q →
      lucasRankOfAppearance L (p ^ k) = lucasRankOfAppearance L p →
      lucasRankOfAppearance L (p ^ (k + 1)) ≠ lucasRankOfAppearance L p →
      ∀ j : ℕ, 1 ≤ j →
        lucasRankOfAppearance L (p ^ j) = p ^ (j - k) * lucasRankOfAppearance L p) ∧
    (∀ r s : ℕ, 0 < r → 0 < s → Int.gcd ((r * s : ℕ) : ℤ) L.q = 1 → r ∣ s →
      lucasRankOfAppearance L r ∣ lucasRankOfAppearance L s) ∧
    (Int.gcd L.p L.q = 1 → ∀ r s : ℕ, 0 < r → 0 < s →
      (Int.gcd (lucasU L r) (lucasU L s) : ℤ) = |lucasU L (Nat.gcd r s)|) ∧
    (∀ r s : ℕ, 0 < r → 0 < s → Nat.gcd r s = 1 → Int.gcd ((r * s : ℕ) : ℤ) L.q = 1 →
      lucasRankOfAppearance L (r * s) =
        Nat.lcm (lucasRankOfAppearance L r) (lucasRankOfAppearance L s)) ∧
    (Int.gcd L.p L.q = 1 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ L.q →
      ∀ n : ℕ, 1 ≤ n → ¬ (p : ℤ) ∣ lucasU L n) ∧
    (Int.gcd L.p L.q = 1 → ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ L.q →
      (p : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) p [ZMOD lucasRankOfAppearance L p])
    := by
  refine ⟨?_, prime_divisibility L, rank_prime_discriminant L, ?_, rank_prime_power L,
    rank_divides L, lucas_strong_gcd L, rank_product L, prime_q_exclusion L, ?_⟩
  · intro r s hr _ hcop
    exact (rank_criterion L r hr hcop).2 s
  · intro p hp hnot
    have hp2 : p ≠ 2 := by
      intro heq
      subst p
      exact hnot ⟨L.q * (L.p ^ 2 - 4 * L.q), by ring⟩
    have hQ : ¬ (p : ℤ) ∣ L.q :=
      fun hd => hnot ((hd.mul_left 2).mul_right (L.p ^ 2 - 4 * L.q))
    have hD : ¬ (p : ℤ) ∣ L.p ^ 2 - 4 * L.q :=
      fun hd => hnot (hd.mul_left (2 * L.q))
    exact (prime_indices L p hp hp2 hQ hD).2
  · intro _ p hp hp2 hQ
    have hc := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hQ
    have hd := ((rank_criterion L p hp.pos
      (Int.isCoprime_iff_gcd_eq_one.mp hc)).2 _).mp (prime_divisibility L p hp hp2 hQ)
    have hnonneg : 0 ≤ (p : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) p := by
      have hpge := hp.two_le
      rcases jacobiSym.trichotomy (L.p ^ 2 - 4 * L.q) p with h | h | h <;> rw [h] <;> omega
    have hz : (lucasRankOfAppearance L p : ℤ) ∣
        (p : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) p := by
      have hcast : (lucasRankOfAppearance L p : ℤ) ∣
          (((p : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) p).toNat : ℤ) := by exact_mod_cast hd
      rwa [Int.toNat_of_nonneg hnonneg] at hcast
    rw [Int.modEq_iff_dvd]
    simpa only [neg_sub] using dvd_neg.mpr hz

end

end MetaMathlibExt
