/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasPeriodSetEqLucasPeriodOrbitLcm
import Mathlib.Data.ZMod.Units
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Push
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageMulMemLucasPeriodSetOfPrimeFactors

/-!
# Orbit lcms at two and three

Finite return computations determine the orbit lcms at two and three. Least period-set
multiples and multiplication without new prime factors give the prime-factor conclusion.

## Main results

* `MetaMathlibExt.lucasPeriodOrbitLcm_two_three` proves the existence criteria, the specified
  orbit lcm values, and preservation of prime factors dividing six along closing orbits.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.9.
-/

namespace MetaMathlibExt

private theorem periodSet_gcd (params : LucasSequenceParams) (a b : ℕ)
    (ha : a ∈ lucasPeriodSet params) (hb : b ∈ lucasPeriodSet params) :
    Nat.gcd a b ∈ lucasPeriodSet params := by
  have hga : ((Nat.gcd a b : ℕ) : ℤ) ∣ (a : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)
  have hgb : ((Nat.gcd a b : ℕ) : ℤ) ∣ (b : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)
  have hpa := (lucasUPeriod_dvd_iff params a a).mp ha.2.2
  have hpb := (lucasUPeriod_dvd_iff params b b).mp hb.2.2
  refine ⟨Nat.gcd_pos_of_pos_left b ha.1,
    ha.2.1.of_isCoprime_of_dvd_left hga, Nat.dvd_gcd ?_ ?_⟩
  · exact (lucasUPeriod_dvd_iff params _ a).mpr ⟨hga.trans hpa.1, hga.trans hpa.2⟩
  · exact (lucasUPeriod_dvd_iff params _ b).mpr ⟨hgb.trans hpb.1, hgb.trans hpb.2⟩

private theorem least_periodSet_dvd (params : LucasSequenceParams) (n l m : ℕ)
    (hl : IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} l)
    (hm : n ∣ m ∧ m ∈ lucasPeriodSet params) : l ∣ m := by
  have hmem : n ∣ Nat.gcd l m ∧ Nat.gcd l m ∈ lucasPeriodSet params :=
    ⟨Nat.dvd_gcd hl.1.1 hm.1, periodSet_gcd params l m hl.1.2 hm.2⟩
  have heq : Nat.gcd l m = l :=
    le_antisymm (Nat.gcd_le_left m hl.1.2.1) (hl.2 hmem)
  exact heq ▸ Nat.gcd_dvd_right l m

private theorem orbit_exists_of_periodSet (params : LucasSequenceParams) (n m : ℕ)
    (hnm : n ∣ m) (hm : m ∈ lucasPeriodSet params) :
    ∃ k, LucasPeriodOrbitCloses params n k := by
  have hreturn := (lucasUPeriod_dvd_iff params m m).mp hm.2.2
  have hinvariant (i : ℕ) : (lucasUPeriod params)^[i] n ∣ m := by
    induction i with
    | zero => simpa using hnm
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have hd : (((lucasUPeriod params)^[i] n : ℕ) : ℤ) ∣ (m : ℤ) :=
        Int.natCast_dvd_natCast.mpr ih
      exact (lucasUPeriod_dvd_iff params _ m).mpr
        ⟨hd.trans hreturn.1, hd.trans hreturn.2⟩
  let f (i : ℕ) : Fin (m + 1) :=
    ⟨(lucasUPeriod params)^[i] n, by
      have hle := Nat.le_of_dvd hm.1 (hinvariant i)
      omega⟩
  have hnon : ¬ Function.Injective f := not_injective_infinite_finite f
  simp only [Function.Injective] at hnon
  push Not at hnon
  obtain ⟨i, j, hij, hne⟩ := hnon
  have heq : (lucasUPeriod params)^[i] n = (lucasUPeriod params)^[j] n :=
    congrArg Fin.val hij
  have hcop (r : ℕ) : IsCoprime (((lucasUPeriod params)^[r] n : ℕ) : ℤ) params.q :=
    hm.2.1.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr (hinvariant r))
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨j - 1, ⟨⟨i, by omega, ?_⟩, fun r _ => hcop r⟩⟩
    have hj : j - 1 + 1 = j := by omega
    rw [hj]
    exact heq.symm
  · refine ⟨i - 1, ⟨⟨j, by omega, ?_⟩, fun r _ => hcop r⟩⟩
    have hi : i - 1 + 1 = i := by omega
    rw [hi]
    exact heq

private def trialStep (p q : ZMod 24) (m : ℕ) (s : ZMod m × ZMod m) : ZMod m × ZMod m :=
  (s.2, (p.val : ZMod m) * s.2 - (q.val : ZMod m) * s.1)

private def trialLeast (p q : ZMod 24) (n m : ℕ) : Prop :=
  Nat.Coprime m q.val ∧ (trialStep p q m)^[m] (0, 1) = (0, 1) ∧
    ∀ d : Fin 25, 0 < d.val → n ∣ d.val → d.val ∣ m →
      (trialStep p q d.val)^[d.val] (0, 1) = (0, 1) → d.val = m

private instance trialLeast_decidable (p q : ZMod 24) (n m : ℕ) :
    Decidable (trialLeast p q n m) := by
  unfold trialLeast
  infer_instance

private theorem cast_val (x : ℤ) (m : ℕ) (hm : m ∣ 24) :
    (((x : ZMod 24).val : ℕ) : ZMod m) = (x : ZMod m) := by
  rw [ZMod.natCast_val, ZMod.cast_intCast hm]

private theorem coprime_val (x : ℤ) (m : ℕ) (hm : m ∣ 24) :
    IsCoprime (m : ℤ) x ↔ Nat.Coprime m (x : ZMod 24).val := by
  rw [← ZMod.isUnit_intCast_iff_isCoprime, ← cast_val x m hm,
    ZMod.isUnit_iff_coprime, Nat.coprime_comm]

private theorem period_dvd_iff_trial (params : LucasSequenceParams) (m r : ℕ)
    (hm : m ∣ 24) : lucasUPeriod params m ∣ r ↔
    (trialStep params.p params.q m)^[r] (0, 1) = (0, 1) := by
  rw [lucasUPeriod, ← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  unfold trialStep
  rw [cast_val params.p m hm, cast_val params.q m hm]
  rfl

private theorem value_of_trialLeast (params : LucasSequenceParams) (n m : ℕ)
    (hn : 0 < n) (hm : 0 < m) (hm24 : m ∣ 24) (hnm : n ∣ m)
    (h : trialLeast params.p params.q n m) :
    (∃ k, LucasPeriodOrbitCloses params n k) ∧ lucasPeriodOrbitLcm params n = m := by
  have hmem : m ∈ lucasPeriodSet params :=
    ⟨hm, (coprime_val params.q m hm24).mpr h.1,
      (period_dvd_iff_trial params m m hm24).mpr h.2.1⟩
  have hc := orbit_exists_of_periodSet params n m hnm hmem
  have hl := (isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm params n hn).1 hc
  have hd := least_periodSet_dvd params n _ m hl ⟨hnm, hmem⟩
  have hle : lucasPeriodOrbitLcm params n < 25 := by
    have hle := Nat.le_of_dvd hm hd
    have hmle := Nat.le_of_dvd (by decide : 0 < 24) hm24
    omega
  exact ⟨hc, h.2.2 ⟨_, hle⟩ hl.1.2.1 hl.1.1 hd
    ((period_dvd_iff_trial params _ _ (hd.trans hm24)).mp hl.1.2.2.2)⟩

private theorem trialLeast_two : ∀ p q : ZMod 24,
    (p.val : ZMod 2) = 0 → (q.val : ZMod 2) = 1 → trialLeast p q 2 2 := by
  decide +kernel

private theorem trialLeast_three : ∀ p q : ZMod 24,
    (p.val : ZMod 3) = -1 → (q.val : ZMod 3) = 1 → trialLeast p q 3 3 := by
  decide +kernel

private theorem trialLeast_six : ∀ p q : ZMod 24,
    ((p.val : ZMod 6) = 1 ∧ (q.val : ZMod 6) = 1 ∨
      (p.val : ZMod 6) = 3 ∧ (q.val : ZMod 6) = -1) →
    trialLeast p q 2 6 ∧ trialLeast p q 3 6 := by
  decide +kernel

private theorem trialLeast_twenty_four : ∀ p q : ZMod 24,
    ((p.val : ZMod 6) = 1 ∨ (p.val : ZMod 6) = -1) →
    (q.val : ZMod 6) = -1 → trialLeast p q 2 24 ∧ trialLeast p q 3 24 := by
  decide +kernel

private theorem trialLeast_nine : ∀ p q : ZMod 24,
    (p.val : ZMod 6) = -1 → (q.val : ZMod 6) = 1 →
      trialLeast p q 2 6 ∧ trialLeast p q 3 3 := by
  decide +kernel

private theorem trialLeast_ten_a : ∀ p q : ZMod 24,
    (p.val : ZMod 6) = 0 → (q.val : ZMod 6) = -1 → trialLeast p q 3 6 := by
  decide +kernel

private theorem trialLeast_ten_b : ∀ p q : ZMod 24,
    (p.val : ZMod 6) = 0 → (q.val : ZMod 6) = 1 → trialLeast p q 3 12 := by
  decide +kernel

private theorem trialLeast_eleven : ∀ p q : ZMod 24,
    (p.val : ZMod 6) = 3 → (q.val : ZMod 6) = 1 →
      trialLeast p q 2 12 ∧ trialLeast p q 3 12 := by
  decide +kernel

private theorem trialLeast_twelve_a : ∀ p q : ZMod 24,
    ((p.val : ZMod 6) = 2 ∨ (p.val : ZMod 6) = -2) →
      (q.val : ZMod 6) = -1 → trialLeast p q 3 24 := by
  decide +kernel

private theorem trialLeast_twelve_b : ∀ p q : ZMod 24,
    (p.val : ZMod 6) = -2 → (q.val : ZMod 6) = 1 → trialLeast p q 3 6 := by
  decide +kernel

private theorem trial_return_twenty_four : ∀ p q : ZMod 24,
    Nat.Coprime 6 q.val → Nat.Coprime 24 q.val ∧
      (trialStep p q 24)^[24] (0, 1) = (0, 1) := by
  decide +kernel

private theorem cast_val_eq_iff (x c : ℤ) (m : ℕ) (hm : m ∣ 24) :
    (((x : ZMod 24).val : ℕ) : ZMod m) = (c : ZMod m) ↔ x ≡ c [ZMOD m] := by
  rw [cast_val x m hm, ZMod.intCast_eq_intCast_iff]

private theorem cast_val_neg_eq_iff (x c : ℤ) (m : ℕ) (hm : m ∣ 24) :
    (((x : ZMod 24).val : ℕ) : ZMod m) = (-c : ZMod m) ↔ -x ≡ c [ZMOD m] := by
  rw [cast_val x m hm, ← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_neg, neg_eq_iff_eq_neg]

private theorem mem_twenty_four (params : LucasSequenceParams)
    (hq : IsCoprime params.q 6) : 24 ∈ lucasPeriodSet params := by
  have h := trial_return_twenty_four params.p params.q
    ((coprime_val params.q 6 (by decide)).mp hq.symm)
  exact ⟨by decide, (coprime_val params.q 24 (by decide)).mpr h.1,
    (period_dvd_iff_trial params 24 24 (by decide)).mpr h.2⟩

private theorem even_two (params : LucasSequenceParams) (hp : Even params.p)
    (hq : Odd params.q) : (∃ k, LucasPeriodOrbitCloses params 2 k) ∧
    lucasPeriodOrbitLcm params 2 = 2 := by
  apply value_of_trialLeast params 2 2 (by decide) (by decide) (by decide) dvd_rfl
  apply trialLeast_two params.p params.q
  · rw [cast_val params.p 2 (by decide)]
    exact hp.intCast_zmod_two
  · rw [cast_val params.q 2 (by decide)]
    exact hq.intCast_zmod_two

private theorem negative_one_three (params : LucasSequenceParams)
    (hp : params.p ≡ -1 [ZMOD 3]) (hq : -params.q ≡ -1 [ZMOD 3]) :
    (∃ k, LucasPeriodOrbitCloses params 3 k) ∧ lucasPeriodOrbitLcm params 3 = 3 := by
  apply value_of_trialLeast params 3 3 (by decide) (by decide) (by decide) dvd_rfl
  apply trialLeast_three params.p params.q
  · exact (cast_val_eq_iff params.p (-1) 3 (by decide)).mpr hp
  · simpa using (cast_val_neg_eq_iff params.q (-1) 3 (by decide)).mpr hq

private def threeStep (p q : ZMod 3) (s : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  (s.2, p * s.2 - q * s.1)

private theorem three_return_iff : ∀ p q : ZMod 3,
    (threeStep p q)^[3] (0, 1) = (0, 1) ↔ p = -1 ∧ q = 1 := by
  decide +kernel

private theorem three_return_twenty_four : ∀ p q : ZMod 3, q ≠ 0 →
    (threeStep p q)^[24] (0, 1) = (0, 1) := by
  decide +kernel

private theorem three_odd_return : ∀ p q : ZMod 3, ∀ r : Fin 25, Odd r.val →
    (threeStep p q)^[r.val] (0, 1) = (0, 1) → p = -1 ∧ q = 1 := by
  decide +kernel

private theorem period_three_dvd_iff (params : LucasSequenceParams) (r : ℕ) :
    lucasUPeriod params 3 ∣ r ↔
      (threeStep params.p params.q)^[r] (0, 1) = (0, 1) := by
  rw [lucasUPeriod, ← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  rfl

private theorem period_two_of_odd (params : LucasSequenceParams)
    (hp : Odd params.p) (hq : Odd params.q) : lucasUPeriod params 2 = 3 := by
  rw [lucasUPeriod, hp.intCast_zmod_two, hq.intCast_zmod_two]
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply Function.minimalPeriod_eq_prime
  · decide +kernel
  · decide +kernel

private theorem period_three_odd (params : LucasSequenceParams)
    (hq : IsCoprime (3 : ℤ) params.q) (hodd : Odd (lucasUPeriod params 3)) :
    params.p ≡ -1 [ZMOD 3] ∧ -params.q ≡ -1 [ZMOD 3] := by
  have hunit := (ZMod.isUnit_intCast_iff_isCoprime params.q 3).mpr hq
  have hreturn := three_return_twenty_four params.p params.q hunit.ne_zero
  have hle := Nat.le_of_dvd (by decide : 0 < 24)
    ((period_three_dvd_iff params 24).mpr hreturn)
  have h := three_odd_return params.p params.q ⟨lucasUPeriod params 3, by omega⟩ hodd
    ((period_three_dvd_iff params _).mp dvd_rfl)
  refine ⟨(ZMod.intCast_eq_intCast_iff _ _ 3).mp (by simpa using h.1), ?_⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ 3).mp
  simpa only [Int.cast_neg, Int.cast_one] using congrArg Neg.neg h.2

private theorem periodSet_three_iff (params : LucasSequenceParams) :
    3 ∈ lucasPeriodSet params ↔
      params.p ≡ -1 [ZMOD 3] ∧ -params.q ≡ -1 [ZMOD 3] := by
  constructor
  · intro hmem
    have h := (three_return_iff params.p params.q).mp
      ((period_three_dvd_iff params 3).mp hmem.2.2)
    refine ⟨(ZMod.intCast_eq_intCast_iff _ _ 3).mp (by simpa using h.1), ?_⟩
    apply (ZMod.intCast_eq_intCast_iff _ _ 3).mp
    simpa only [Int.cast_neg, Int.cast_one] using congrArg Neg.neg h.2
  · rintro ⟨hp, hq⟩
    have hp' : (params.p : ZMod 3) = -1 :=
      (ZMod.intCast_eq_intCast_iff _ _ 3).mpr hp
    have hq' : (params.q : ZMod 3) = 1 := by
      have h := (ZMod.intCast_eq_intCast_iff _ _ 3).mpr hq
      simpa only [Int.cast_neg, neg_neg, Int.cast_one] using congrArg Neg.neg h
    refine ⟨by decide, ?_, (period_three_dvd_iff params 3).mpr
      ((three_return_iff params.p params.q).mpr ⟨hp', hq'⟩)⟩
    apply (ZMod.isUnit_intCast_iff_isCoprime params.q 3).mp
    rw [hq']
    exact isUnit_one

private theorem orbit_initial_coprime (params : LucasSequenceParams) (n : ℕ)
    (h : ∃ k, LucasPeriodOrbitCloses params n k) :
    IsCoprime (n : ℤ) params.q ∧ IsCoprime (lucasUPeriod params n : ℤ) params.q := by
  obtain ⟨k, hk⟩ := h
  refine ⟨by simpa using hk.2 0 (Nat.zero_le k), ?_⟩
  cases k with
  | zero =>
    obtain ⟨j, hj, heq⟩ := hk.1
    have hj0 : j = 0 := by omega
    subst j
    have heq' : lucasUPeriod params n = n := by simpa using heq
    rw [heq']
    simpa using hk.2 0 (by decide)
  | succ k => simpa using hk.2 1 (by omega)

private theorem orbit_three_alternatives (params : LucasSequenceParams)
    (h : ∃ k, LucasPeriodOrbitCloses params 3 k) :
    lucasPeriodOrbitLcm params 3 = 3 ∨ 6 ∣ lucasPeriodOrbitLcm params 3 := by
  have hl := (isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm params 3 (by decide)).1 h
  rcases Nat.even_or_odd (lucasPeriodOrbitLcm params 3) with heven | hodd
  · right
    exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp heven) hl.1.1
  · left
    have hd : lucasUPeriod params 3 ∣ lucasPeriodOrbitLcm params 3 := by
      have hret := (lucasUPeriod_dvd_iff params _ _).mp hl.1.2.2.2
      have h3 := Int.natCast_dvd_natCast.mpr hl.1.1
      exact (lucasUPeriod_dvd_iff params 3 _).mpr ⟨h3.trans hret.1, h3.trans hret.2⟩
    have hcong := period_three_odd params (orbit_initial_coprime params 3 h).1
      (hodd.of_dvd_nat hd)
    exact (negative_one_three params hcong.1 hcong.2).2

private theorem trial_exception_upgrade : ∀ q : ZMod 24,
    (q.val : ZMod 2) = 1 → (q.val : ZMod 3) = 1 → (q.val : ZMod 6) = 1 := by
  decide +kernel

private theorem exception_upgrade (params : LucasSequenceParams)
    (hq : IsCoprime params.q 6)
    (h : params.p ≡ -1 [ZMOD 3] ∧ -params.q ≡ -1 [ZMOD 3]) :
    params.p ≡ -1 [ZMOD 3] ∧ -params.q ≡ -1 [ZMOD 6] := by
  have hqodd : Odd params.q := Int.isCoprime_two_left.mp
    (hq.symm.of_isCoprime_of_dvd_left (by decide : (2 : ℤ) ∣ 6))
  have hq2 : ((params.q : ZMod 24).val : ZMod 2) = 1 := by
    rw [cast_val params.q 2 (by decide)]
    exact hqodd.intCast_zmod_two
  have hq3 : ((params.q : ZMod 24).val : ZMod 3) = 1 := by
    simpa using (cast_val_neg_eq_iff params.q (-1) 3 (by decide)).mpr h.2
  exact ⟨h.1, (cast_val_neg_eq_iff params.q (-1) 6 (by decide)).mp
    (by simpa using trial_exception_upgrade params.q hq2 hq3)⟩

private theorem orbit_three_eq_three_iff (params : LucasSequenceParams) :
    ((∃ k, LucasPeriodOrbitCloses params 3 k) ∧ lucasPeriodOrbitLcm params 3 = 3) ↔
      params.p ≡ -1 [ZMOD 3] ∧ -params.q ≡ -1 [ZMOD 3] := by
  constructor
  · rintro ⟨hc, heq⟩
    have hl := (isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm params 3 (by decide)).1 hc
    exact (periodSet_three_iff params).mp (heq ▸ hl.1.2)
  · rintro ⟨hp, hq⟩
    exact negative_one_three params hp hq

private theorem orbit_three_six_iff (params : LucasSequenceParams) :
    ((∃ k, LucasPeriodOrbitCloses params 3 k) ∧ 6 ∣ lucasPeriodOrbitLcm params 3) ↔
      IsCoprime params.q 6 ∧ ¬ (params.p ≡ -1 [ZMOD 3] ∧ -params.q ≡ -1 [ZMOD 6]) := by
  constructor
  · rintro ⟨hc, hd⟩
    have hl := (isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm params 3 (by decide)).1 hc
    refine ⟨(hl.1.2.2.1.of_isCoprime_of_dvd_left
      (Int.natCast_dvd_natCast.mpr hd)).symm, ?_⟩
    intro h
    have hq3 := h.2.of_dvd (by decide : (3 : ℤ) ∣ 6)
    have heq := (negative_one_three params h.1 hq3).2
    rw [heq] at hd
    norm_num at hd
  · rintro ⟨hq, hnot⟩
    have hc := orbit_exists_of_periodSet params 3 24 (by decide) (mem_twenty_four params hq)
    refine ⟨hc, ?_⟩
    rcases orbit_three_alternatives params hc with heq | hd
    · exact (hnot (exception_upgrade params hq
        ((orbit_three_eq_three_iff params).mp ⟨hc, heq⟩))).elim
    · exact hd

private theorem orbit_two_odd_iff (params : LucasSequenceParams)
    (hp : Odd params.p) (hq : Odd params.q) :
    (∃ k, LucasPeriodOrbitCloses params 2 k) ↔ IsCoprime params.q 3 := by
  constructor
  · intro hc
    have hl := (isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm params 2 (by decide)).1 hc
    have hret := (lucasUPeriod_dvd_iff params _ _).mp hl.1.2.2.2
    have h2 := Int.natCast_dvd_natCast.mpr hl.1.1
    have hd : lucasUPeriod params 2 ∣ lucasPeriodOrbitLcm params 2 :=
      (lucasUPeriod_dvd_iff params 2 _).mpr ⟨h2.trans hret.1, h2.trans hret.2⟩
    rw [period_two_of_odd params hp hq] at hd
    exact (hl.1.2.2.1.of_isCoprime_of_dvd_left
      (Int.natCast_dvd_natCast.mpr hd)).symm
  · intro hq3
    have hq6 : IsCoprime params.q 6 := by
      simpa using (hq.isCoprime_two).mul_right hq3
    exact orbit_exists_of_periodSet params 2 24 (by decide) (mem_twenty_four params hq6)

private theorem orbit_two_even_iff (params : LucasSequenceParams) (hp : Even params.p) :
    (∃ k, LucasPeriodOrbitCloses params 2 k) ↔ Odd params.q := by
  exact ⟨fun hc => Int.isCoprime_two_left.mp (orbit_initial_coprime params 2 hc).1,
    fun hq => (even_two params hp hq).1⟩

private theorem prime_dvd_six (l : ℕ) (hl : l.Prime) (hd : l ∣ 6) : l = 2 ∨ l = 3 := by
  change l ∣ 2 * 3 at hd
  rcases hl.dvd_mul.mp hd with h | h
  · rcases (Nat.dvd_prime Nat.prime_two).mp h with heq | heq
    · exact (hl.ne_one heq).elim
    · exact Or.inl heq
  · rcases (Nat.dvd_prime Nat.prime_three).mp h with heq | heq
    · exact (hl.ne_one heq).elim
    · exact Or.inr heq

private theorem prime_dvd_twenty_four (l : ℕ) (hl : l.Prime) (hd : l ∣ 24) : l ∣ 6 := by
  have h : l ∣ 2 ^ 3 * 3 := by simpa using hd
  rcases hl.dvd_mul.mp h with h | h
  · exact (hl.dvd_of_dvd_pow h).trans (by decide : 2 ∣ 6)
  · exact h.trans (by decide : 3 ∣ 6)

private theorem smooth_seed (params : LucasSequenceParams) (n : ℕ)
    (hs : ∀ l : ℕ, l.Prime → l ∣ n → l ∣ 6)
    (hc : ∃ k, LucasPeriodOrbitCloses params n k) :
    ∃ m : ℕ, m ∈ lucasPeriodSet params ∧
      (∀ l : ℕ, l.Prime → l ∣ n → l ∣ m) ∧
      ∀ l : ℕ, l.Prime → l ∣ m → l ∣ 6 := by
  have hcop := orbit_initial_coprime params n hc
  by_cases hn1 : n = 1
  · refine ⟨1, ⟨by decide, isCoprime_one_left, ?_⟩, ?_, ?_⟩
    · exact (lucasUPeriod_dvd_iff params 1 1).mpr ⟨one_dvd _, one_dvd _⟩
    · simpa only [hn1] using fun l (_ : l.Prime) (hd : l ∣ 1) => hd
    · intro l hl hd
      exact (hl.not_dvd_one hd).elim
  obtain ⟨l, hl, hln⟩ := Nat.exists_prime_and_dvd hn1
  have hlcase := prime_dvd_six l hl (hs l hl hln)
  by_cases hq2 : IsCoprime (2 : ℤ) params.q
  · by_cases hq3 : IsCoprime (3 : ℤ) params.q
    · have hq6 : IsCoprime params.q 6 := by simpa using (hq2.mul_left hq3).symm
      refine ⟨24, mem_twenty_four params hq6, ?_, prime_dvd_twenty_four⟩
      intro l hl hd
      exact (hs l hl hd).trans (by decide : 6 ∣ 24)
    · have h3n : ¬ 3 ∣ n := fun hd => hq3
        (hcop.1.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hd))
      have h2n : 2 ∣ n := by
        rcases hlcase with rfl | rfl
        · exact hln
        · exact (h3n hln).elim
      have hpeven : Even params.p := by
        rcases Int.even_or_odd params.p with hp | hp
        · exact hp
        · have hqodd := Int.isCoprime_two_left.mp hq2
          have hret := (lucasUPeriod_dvd_iff params n _).mp dvd_rfl
          have hd2 := Int.natCast_dvd_natCast.mpr h2n
          have hd : lucasUPeriod params 2 ∣ lucasUPeriod params n :=
            (lucasUPeriod_dvd_iff params 2 _).mpr
              ⟨hd2.trans hret.1, hd2.trans hret.2⟩
          rw [period_two_of_odd params hp hqodd] at hd
          exact (hq3 (hcop.2.of_isCoprime_of_dvd_left
            (Int.natCast_dvd_natCast.mpr hd))).elim
      have hv := even_two params hpeven (Int.isCoprime_two_left.mp hq2)
      have hleast := (isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm params 2 (by decide)).1 hv.1
      refine ⟨2, hv.2 ▸ hleast.1.2, ?_, fun l _ hd => hd.trans (by decide : 2 ∣ 6)⟩
      intro l hl hd
      rcases prime_dvd_six l hl (hs l hl hd) with rfl | rfl
      · exact dvd_rfl
      · exact (h3n hd).elim
  · have h2n : ¬ 2 ∣ n := fun hd => hq2
      (hcop.1.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hd))
    have h3n : 3 ∣ n := by
      rcases hlcase with rfl | rfl
      · exact (h2n hln).elim
      · exact hln
    have hqeven : Even params.q := by
      rcases Int.even_or_odd params.q with hq | hq
      · exact hq
      · exact (hq2 (Int.isCoprime_two_left.mpr hq)).elim
    have hpiodd : Odd (lucasUPeriod params n) := by
      have h := hcop.2.of_isCoprime_of_dvd_right (even_iff_two_dvd.mp hqeven)
      exact_mod_cast Int.isCoprime_two_right.mp h
    have hret := (lucasUPeriod_dvd_iff params n _).mp dvd_rfl
    have hd3 := Int.natCast_dvd_natCast.mpr h3n
    have hd : lucasUPeriod params 3 ∣ lucasUPeriod params n :=
      (lucasUPeriod_dvd_iff params 3 _).mpr ⟨hd3.trans hret.1, hd3.trans hret.2⟩
    have hcong := period_three_odd params
      (hcop.1.of_isCoprime_of_dvd_left hd3) (hpiodd.of_dvd_nat hd)
    refine ⟨3, (periodSet_three_iff params).mpr hcong, ?_,
      fun l _ hd => hd.trans (by decide : 3 ∣ 6)⟩
    intro l hl hd
    rcases prime_dvd_six l hl (hs l hl hd) with rfl | rfl
    · exact (h2n hd).elim
    · exact dvd_rfl

private theorem orbit_smooth (params : LucasSequenceParams) (n : ℕ) (hn : 0 < n)
    (hs : ∀ l : ℕ, l.Prime → l ∣ n → l ∣ 6)
    (hc : ∃ k, LucasPeriodOrbitCloses params n k) :
    ∀ l : ℕ, l.Prime → l ∣ lucasPeriodOrbitLcm params n → l ∣ 6 := by
  obtain ⟨m, hm, hnm, hm6⟩ := smooth_seed params n hs hc
  have hmem := (mul_mem_lucasPeriodSet_of_primeFactors params n m hn hm hnm).1
  have hl := (isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm params n hn).1 hc
  have hd := least_periodSet_dvd params n _ (n * m) hl ⟨dvd_mul_right n m, hmem⟩
  intro l hprime hdiv
  rcases hprime.dvd_mul.mp (hdiv.trans hd) with h | h
  · exact hs l hprime h
  · exact hm6 l hprime h

private theorem both_values_of_trialLeast (params : LucasSequenceParams) (m : ℕ)
    (hm : 0 < m) (hm24 : m ∣ 24) (h2m : 2 ∣ m) (h3m : 3 ∣ m)
    (h : trialLeast params.p params.q 2 m ∧ trialLeast params.p params.q 3 m) :
    (∃ k, LucasPeriodOrbitCloses params 2 k) ∧ (∃ k, LucasPeriodOrbitCloses params 3 k) ∧
      lucasPeriodOrbitLcm params 2 = m ∧ lucasPeriodOrbitLcm params 3 = m := by
  obtain ⟨hc2, heq2⟩ := value_of_trialLeast params 2 m (by decide) hm hm24 h2m h.1
  obtain ⟨hc3, heq3⟩ := value_of_trialLeast params 3 m (by decide) hm hm24 h3m h.2
  exact ⟨hc2, hc3, heq2, heq3⟩

@[expose] public section

/-- **The orbit lcms $L(2)$ and $L(3)$.** Let $P$ and $Q \ne 0$ be integers, write $a = P$ and
$b = -Q$, and let $U$ be the Lucas sequence given by $U_0 = 0$, $U_1 = 1$ and
$U_{k+2} = P U_{k+1} - Q U_k$. Let $\pi_U(m)$ be the period of $U$ modulo $m$ and $\pi_U^i$ its
$i$-th iterate, with $\pi_U^0(m) = m$. Say that $L(m)$ exists if the period orbit of $m$ closes at
some step $k$, meaning that $\pi_U^i(m)$ is coprime to $Q$ for all $i \le k$ and
$\pi_U^{k+1}(m) = \pi_U^j(m)$ for some $j \le k$; then, with $\omega(m)$ the least such $k$,
$L(m) = \operatorname{lcm}(\pi_U^0(m), \dots, \pi_U^{\omega(m)}(m))$. Then:
(i) if $a$ and $b$ are odd, then $L(2)$ exists if and only if $\gcd(b, 3) = 1$;
(ii) if $a$ is even, then $L(2)$ exists if and only if $b$ is odd;
(iii) if $L(3)$ exists, then $L(3) = 3$ or $6 \mid L(3)$;
(iv) $L(3)$ exists and equals $3$ if and only if $a \equiv b \equiv -1 \pmod 3$;
(v) $L(3)$ exists and is divisible by $6$ if and only if $\gcd(b, 6) = 1$ and not both
$a \equiv -1 \pmod 3$ and $b \equiv -1 \pmod 6$;
(vi) if $a$ is even and $b$ is odd, then $L(2)$ exists and $L(2) = 2$.
In each of the following cases, with all congruences modulo $6$, every $L(m)$ named exists and
has the given value:
(vii) if $a \equiv \pm 1$ and $b \equiv 1$, then $L(2) = L(3) = 24$;
(viii) if $a \equiv 1$ and $b \equiv -1$, or $a \equiv 3$ and $b \equiv 1$, then
$L(2) = L(3) = 6$;
(ix) if $a \equiv -1$ and $b \equiv -1$, then $L(2) = 6$ and $L(3) = 3$;
(x) if $a \equiv 0$, then $L(3) = 6$ when $b \equiv 1$, and $L(3) = 12$ when $b \equiv -1$;
(xi) if $a \equiv 3$ and $b \equiv -1$, then $L(2) = L(3) = 12$;
(xii) if $a \equiv \pm 2$ and $b \equiv 1$, then $L(3) = 24$, and if $a \equiv -2$ and
$b \equiv -1$, then $L(3) = 6$.
Finally, (xiii) if $n > 0$, every prime factor of $n$ divides $6$ and $L(n)$ exists, then every
prime factor of $L(n)$ divides $6$.

The second half of (xii) is false as printed in the paper for $a \equiv 2 \pmod 6$ and is
restricted here to $a \equiv -2 \pmod 6$: for $(a, b) = (2, 5)$, a nondegenerate pair, one has
$\pi_U(3) = 3$, so $L(3) = 3$, in line with (iv).

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.9
(`integers-2024-A36-thm-2-9`). -/
public theorem lucasPeriodOrbitLcm_two_three (params : LucasSequenceParams) :
    (Odd params.p → Odd params.q →
      ((∃ k, LucasPeriodOrbitCloses params 2 k) ↔ IsCoprime params.q 3)) ∧
    (Even params.p → ((∃ k, LucasPeriodOrbitCloses params 2 k) ↔ Odd params.q)) ∧
    ((∃ k, LucasPeriodOrbitCloses params 3 k) →
      lucasPeriodOrbitLcm params 3 = 3 ∨ 6 ∣ lucasPeriodOrbitLcm params 3) ∧
    (((∃ k, LucasPeriodOrbitCloses params 3 k) ∧ lucasPeriodOrbitLcm params 3 = 3) ↔
      params.p ≡ -1 [ZMOD 3] ∧ -params.q ≡ -1 [ZMOD 3]) ∧
    (((∃ k, LucasPeriodOrbitCloses params 3 k) ∧ 6 ∣ lucasPeriodOrbitLcm params 3) ↔
      IsCoprime params.q 6 ∧ ¬ (params.p ≡ -1 [ZMOD 3] ∧ -params.q ≡ -1 [ZMOD 6])) ∧
    (Even params.p → Odd params.q →
      (∃ k, LucasPeriodOrbitCloses params 2 k) ∧ lucasPeriodOrbitLcm params 2 = 2) ∧
    ((params.p ≡ 1 [ZMOD 6] ∨ params.p ≡ -1 [ZMOD 6]) → -params.q ≡ 1 [ZMOD 6] →
      (∃ k, LucasPeriodOrbitCloses params 2 k) ∧ (∃ k, LucasPeriodOrbitCloses params 3 k) ∧
      lucasPeriodOrbitLcm params 2 = 24 ∧ lucasPeriodOrbitLcm params 3 = 24) ∧
    ((params.p ≡ 1 [ZMOD 6] ∧ -params.q ≡ -1 [ZMOD 6] ∨
        params.p ≡ 3 [ZMOD 6] ∧ -params.q ≡ 1 [ZMOD 6]) →
      (∃ k, LucasPeriodOrbitCloses params 2 k) ∧ (∃ k, LucasPeriodOrbitCloses params 3 k) ∧
      lucasPeriodOrbitLcm params 2 = 6 ∧ lucasPeriodOrbitLcm params 3 = 6) ∧
    (params.p ≡ -1 [ZMOD 6] → -params.q ≡ -1 [ZMOD 6] →
      (∃ k, LucasPeriodOrbitCloses params 2 k) ∧ (∃ k, LucasPeriodOrbitCloses params 3 k) ∧
      lucasPeriodOrbitLcm params 2 = 6 ∧ lucasPeriodOrbitLcm params 3 = 3) ∧
    (params.p ≡ 0 [ZMOD 6] → -params.q ≡ 1 [ZMOD 6] →
      (∃ k, LucasPeriodOrbitCloses params 3 k) ∧ lucasPeriodOrbitLcm params 3 = 6) ∧
    (params.p ≡ 0 [ZMOD 6] → -params.q ≡ -1 [ZMOD 6] →
      (∃ k, LucasPeriodOrbitCloses params 3 k) ∧ lucasPeriodOrbitLcm params 3 = 12) ∧
    (params.p ≡ 3 [ZMOD 6] → -params.q ≡ -1 [ZMOD 6] →
      (∃ k, LucasPeriodOrbitCloses params 2 k) ∧ (∃ k, LucasPeriodOrbitCloses params 3 k) ∧
      lucasPeriodOrbitLcm params 2 = 12 ∧ lucasPeriodOrbitLcm params 3 = 12) ∧
    ((params.p ≡ 2 [ZMOD 6] ∨ params.p ≡ -2 [ZMOD 6]) → -params.q ≡ 1 [ZMOD 6] →
      (∃ k, LucasPeriodOrbitCloses params 3 k) ∧ lucasPeriodOrbitLcm params 3 = 24) ∧
    (params.p ≡ -2 [ZMOD 6] → -params.q ≡ -1 [ZMOD 6] →
      (∃ k, LucasPeriodOrbitCloses params 3 k) ∧ lucasPeriodOrbitLcm params 3 = 6) ∧
    ∀ n : ℕ, 0 < n → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ∣ 6) →
      (∃ k, LucasPeriodOrbitCloses params n k) →
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ lucasPeriodOrbitLcm params n → ℓ ∣ 6
    := by
  refine ⟨orbit_two_odd_iff params, orbit_two_even_iff params,
    orbit_three_alternatives params, orbit_three_eq_three_iff params,
    orbit_three_six_iff params, even_two params, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    orbit_smooth params⟩
  · intro hp hq
    apply both_values_of_trialLeast params 24 (by decide) (by decide) (by decide) (by decide)
    apply trialLeast_twenty_four params.p params.q
    · exact hp.imp ((cast_val_eq_iff params.p 1 6 (by decide)).mpr)
        ((cast_val_eq_iff params.p (-1) 6 (by decide)).mpr)
    · simpa using (cast_val_neg_eq_iff params.q 1 6 (by decide)).mpr hq
  · intro h
    apply both_values_of_trialLeast params 6 (by decide) (by decide) (by decide) (by decide)
    apply trialLeast_six params.p params.q
    rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact Or.inl ⟨(cast_val_eq_iff params.p 1 6 (by decide)).mpr hp,
        by simpa using (cast_val_neg_eq_iff params.q (-1) 6 (by decide)).mpr hq⟩
    · exact Or.inr ⟨(cast_val_eq_iff params.p 3 6 (by decide)).mpr hp,
        by simpa using (cast_val_neg_eq_iff params.q 1 6 (by decide)).mpr hq⟩
  · intro hp hq
    have h := trialLeast_nine params.p params.q
      ((cast_val_eq_iff params.p (-1) 6 (by decide)).mpr hp)
      (by simpa using (cast_val_neg_eq_iff params.q (-1) 6 (by decide)).mpr hq)
    obtain ⟨hc2, heq2⟩ := value_of_trialLeast params 2 6 (by decide) (by decide)
      (by decide) (by decide) h.1
    obtain ⟨hc3, heq3⟩ := value_of_trialLeast params 3 3 (by decide) (by decide)
      (by decide) dvd_rfl h.2
    exact ⟨hc2, hc3, heq2, heq3⟩
  · intro hp hq
    apply value_of_trialLeast params 3 6 (by decide) (by decide) (by decide) (by decide)
    apply trialLeast_ten_a params.p params.q
    · exact (cast_val_eq_iff params.p 0 6 (by decide)).mpr hp
    · simpa using (cast_val_neg_eq_iff params.q 1 6 (by decide)).mpr hq
  · intro hp hq
    apply value_of_trialLeast params 3 12 (by decide) (by decide) (by decide) (by decide)
    apply trialLeast_ten_b params.p params.q
    · exact (cast_val_eq_iff params.p 0 6 (by decide)).mpr hp
    · simpa using (cast_val_neg_eq_iff params.q (-1) 6 (by decide)).mpr hq
  · intro hp hq
    apply both_values_of_trialLeast params 12 (by decide) (by decide) (by decide) (by decide)
    apply trialLeast_eleven params.p params.q
    · exact (cast_val_eq_iff params.p 3 6 (by decide)).mpr hp
    · simpa using (cast_val_neg_eq_iff params.q (-1) 6 (by decide)).mpr hq
  · intro hp hq
    apply value_of_trialLeast params 3 24 (by decide) (by decide) (by decide) (by decide)
    apply trialLeast_twelve_a params.p params.q
    · exact hp.imp ((cast_val_eq_iff params.p 2 6 (by decide)).mpr)
        ((cast_val_eq_iff params.p (-2) 6 (by decide)).mpr)
    · simpa using (cast_val_neg_eq_iff params.q 1 6 (by decide)).mpr hq
  · intro hp hq
    apply value_of_trialLeast params 3 6 (by decide) (by decide) (by decide) (by decide)
    apply trialLeast_twelve_b params.p params.q
    · exact (cast_val_eq_iff params.p (-2) 6 (by decide)).mpr hp
    · simpa using (cast_val_neg_eq_iff params.q (-1) 6 (by decide)).mpr hq

end

end MetaMathlibExt
