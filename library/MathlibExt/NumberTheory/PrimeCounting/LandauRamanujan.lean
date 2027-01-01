/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Floor.Semifield

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.SumTwoSquares
import MathlibExt.NumberTheory.PrimeCounting.ModFourMeanValue

namespace MetaMathlibExt

open Asymptotics Filter Finset Nat Chebyshev ArithmeticFunction
open scoped Topology

attribute [local instance] Classical.propDecidable

/-- Indicator of positive integers all of whose prime factors satisfy `P`. -/
private noncomputable def lrInd (P : ℕ → Prop) (n : ℕ) : ℝ :=
  if n ≠ 0 ∧ ∀ p ∈ n.primeFactors, P p then 1 else 0

/-- Indicator of positive integers with no prime factor `≡ 3 mod 4`. -/
private noncomputable abbrev lrH (n : ℕ) : ℝ := lrInd (fun p => p % 4 ≠ 3) n

/-- Indicator of positive integers all of whose prime factors are `≡ 3 mod 4`. -/
private noncomputable abbrev lrG (k : ℕ) : ℝ := lrInd (fun p => p % 4 = 3) k

/-- For every predicate `P`, `lrInd P` vanishes at `0`. -/
private lemma lrInd_zero (P : ℕ → Prop) : lrInd P 0 = 0 := by simp [lrInd]

/-- For every predicate `P`, `lrInd P` equals `1` at `1`. -/
private lemma lrInd_one (P : ℕ → Prop) : lrInd P 1 = 1 := by simp [lrInd]

/-- For every predicate `P` and every `n`, `lrInd P n` is `1` or `0`. -/
private lemma lrInd_eq_or (P : ℕ → Prop) (n : ℕ) : lrInd P n = 1 ∨ lrInd P n = 0 :=
  ite_eq_or_eq _ _ _

/-- For every predicate `P` and every `n`, `lrInd P n` is nonnegative. -/
private lemma lrInd_nonneg (P : ℕ → Prop) (n : ℕ) : 0 ≤ lrInd P n := by
  rcases lrInd_eq_or P n with h | h <;> simp [h]

/-- For every predicate `P` and every `n`, `lrInd P n` is at most `1`. -/
private lemma lrInd_le_one (P : ℕ → Prop) (n : ℕ) : lrInd P n ≤ 1 := by
  rcases lrInd_eq_or P n with h | h <;> simp [h]

/-- For every predicate `P` and all natural numbers `m` and `n`, the value of `lrInd P` at
`m * n` is the product of its values at `m` and `n`. -/
private lemma lrInd_mul (P : ℕ → Prop) (m n : ℕ) :
    lrInd P (m * n) = lrInd P m * lrInd P n := by
  by_cases hm : m = 0
  · simp [lrInd, hm]
  by_cases hn : n = 0
  · simp [lrInd, hn]
  simp only [lrInd, ite_zero_mul_ite_zero, Nat.primeFactors_mul hm hn, Finset.forall_mem_union]
  simp [hm, hn]

/-- If `lrInd P m = 1` and `lrInd P n = 1`, then `lrInd P (m * n) = 1`. -/
private lemma lrInd_mul_eq_one {P : ℕ → Prop} {m n : ℕ} (hm : lrInd P m = 1)
    (hn : lrInd P n = 1) : lrInd P (m * n) = 1 := by
  rw [lrInd_mul, hm, hn, one_mul]

/-- For every predicate `P` and every `n`, `lrInd P n = 1` exactly when `n` is nonzero and
every prime factor of `n` satisfies `P`. -/
private lemma lrInd_eq_one {P : ℕ → Prop} {n : ℕ} :
    lrInd P n = 1 ↔ n ≠ 0 ∧ ∀ p ∈ n.primeFactors, P p := by
  simp [lrInd]

/-- `H(x)`: count of `n ≤ x` with `lrH n = 1`. -/
private noncomputable def lrCount (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n

private lemma lrCount_nonneg (x : ℝ) : 0 ≤ lrCount x :=
  Finset.sum_nonneg fun n _ => lrInd_nonneg _ n

private lemma lrCount_le {y : ℝ} (hy : 0 ≤ y) : lrCount y ≤ y := by
  calc lrCount y = ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, lrH n := rfl
    _ ≤ ∑ _n ∈ Finset.Ioc 0 ⌊y⌋₊, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => lrInd_le_one _ n
    _ = (⌊y⌋₊ : ℝ) := by simp [Finset.sum_const, Nat.card_Ioc]
    _ ≤ y := Nat.floor_le hy

/-- `lrH` on a prime is determined by the residue of the prime mod 4. -/
private lemma lrH_prime_eq {p : ℕ} (hp : p.Prime) :
    lrH p = if p % 4 = 3 then 0 else 1 := by
  simp [lrH, lrInd, hp.ne_zero, hp.primeFactors, ite_not]

/-- `B(x)`: the `k`-sum in the two-squares decomposition. -/
private noncomputable def lrB (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, lrG k * lrCount (x / (k : ℝ) ^ 2)

/-- If `lrH m = 1`, then no prime `p ≡ 3 mod 4` divides `m`. -/
private lemma lr_not_dvd_of_lrH {p m : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (hm : lrH m = 1) : ¬ p ∣ m := by
  intro hdvd
  obtain ⟨hm0, hall⟩ := lrInd_eq_one.mp hm
  exact hall p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩) hp3

/-- A product `k ^ 2 * m` with `lrH m = 1` is a sum of two squares
(the `k ^ 2` part always contributes even valuations). -/
private lemma lr_sq_mul_mem {k m : ℕ} (hk0 : k ≠ 0) (hm0 : m ≠ 0)
    (hm : lrH m = 1) :
    ∃ a b : ℕ, k ^ 2 * m = a ^ 2 + b ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro q hq hq3
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hqP⟩
  have h1 : multiplicity q m = 0 :=
    multiplicity_eq_zero_of_not_dvd (lr_not_dvd_of_lrH hqP hq3 hm)
  have h2 : multiplicity q (k ^ 2 * m) = 2 * multiplicity q k := by
    rw [Nat.multiplicity_mul (pow_ne_zero 2 hk0) hm0, Nat.multiplicity_pow, h1, add_zero]
  rw [Nat.padicValNat_def, h2]
  exact ⟨multiplicity q k, by ring⟩

/-- If `k ^ 2 * m = k' ^ 2 * m'` with `lrG k = 1` and `lrH m' = 1`, then `k` divides `k'`. -/
private lemma lr_dvd_of_sq_mul_eq {k m k' m' : ℕ} (hk : lrG k = 1) (hm' : lrH m' = 1)
    (h : k ^ 2 * m = k' ^ 2 * m') : k ∣ k' := by
  have hco : k.Coprime m' := Nat.coprime_of_dvd fun p hp hpk =>
    lr_not_dvd_of_lrH hp ((lrInd_eq_one.mp hk).2 p
      (Nat.mem_primeFactors.mpr ⟨hp, hpk, (lrInd_eq_one.mp hk).1⟩)) hm'
  exact (Nat.pow_dvd_pow_iff two_ne_zero).mp
    ((hco.pow_left 2).dvd_of_dvd_mul_right (Dvd.intro m h))

/-- Uniqueness of the `k ^ 2 * m` decomposition: if `k ^ 2 * m = k' ^ 2 * m'` with
`lrG k = lrH m = 1` and `lrG k' = lrH m' = 1`, then `k = k'` and `m = m'`. -/
private lemma lr_sq_mul_inj {k m k' m' : ℕ}
    (hk : lrG k = 1) (hm : lrH m = 1) (hk' : lrG k' = 1) (hm' : lrH m' = 1)
    (h : k ^ 2 * m = k' ^ 2 * m') : k = k' ∧ m = m' := by
  obtain rfl := Nat.dvd_antisymm (lr_dvd_of_sq_mul_eq hk hm' h)
    (lr_dvd_of_sq_mul_eq hk' hm h.symm)
  exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero 2 (lrInd_eq_one.mp hk).1) h⟩

/-- Every nonzero `a` splits as `k * h` with `lrG k = lrH h = 1`. -/
private lemma lr_exists_mul {a : ℕ} (ha : a ≠ 0) :
    ∃ k h : ℕ, lrG k = 1 ∧ lrH h = 1 ∧ k * h = a := by
  induction a using induction_on_primes with
  | zero => exact absurd rfl ha
  | one => exact ⟨1, 1, lrInd_one _, lrInd_one _, one_mul 1⟩
  | prime_mul p a hp ih =>
    obtain ⟨k, h, hk, hh, rfl⟩ := ih (right_ne_zero_of_mul ha)
    by_cases hp3 : p % 4 = 3
    · have hpG : lrG p = 1 := by simp [lrInd, hp.ne_zero, hp.primeFactors, hp3]
      exact ⟨p * k, h, lrInd_mul_eq_one hpG hk, hh, mul_assoc p k h⟩
    · have hpH : lrH p = 1 := by rw [lrH_prime_eq hp, ite_eq_right hp3]
      exact ⟨k, p * h, hk, lrInd_mul_eq_one hpH hh, mul_left_comm k p h⟩

/-- Every positive sum of two squares splits as `k ^ 2 * m` with `lrG k = lrH m = 1`. -/
private lemma lr_exists_sq_mul {n : ℕ} (hn1 : 1 ≤ n)
    (hsq : ∃ a b : ℕ, n = a ^ 2 + b ^ 2) :
    ∃ k m : ℕ, lrG k = 1 ∧ lrH m = 1 ∧ k ^ 2 * m = n := by
  obtain ⟨a, b, rfl, hb⟩ := Nat.eq_sq_add_sq_iff_eq_sq_mul.mp hsq
  obtain ⟨ha0, hb0⟩ := mul_ne_zero_iff.mp (Nat.one_le_iff_ne_zero.mp hn1)
  obtain ⟨k, h, hk, hh, rfl⟩ := lr_exists_mul (pow_ne_zero_iff two_ne_zero |>.mp ha0)
  have hbH : lrH b = 1 := lrInd_eq_one.mpr ⟨hb0, fun p hp =>
    Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hp hb⟩
  exact ⟨k, h * h * b, hk, lrInd_mul_eq_one (lrInd_mul_eq_one hh hh) hbH, by ring⟩

/-- Decomposition of the two-squares count: for every real `x`, the number of `n ≤ x`, `n ≥ 1`,
that are a sum of two squares equals `B(x)`. -/
private lemma lr_twoSq_count_eq (x : ℝ) :
    ((Finset.filter (fun n : ℕ => ∃ a b : ℕ, n = a ^ 2 + b ^ 2)
      (Finset.Ioc 0 ⌊x⌋₊)).card : ℝ) = lrB x := by
  classical
  set T : Finset (Σ _ : ℕ, ℕ) := (Finset.Ioc 0 ⌊x⌋₊).sigma
    (fun k => (Finset.Ioc 0 ⌊x⌋₊).filter
      (fun m => lrG k = 1 ∧ lrH m = 1 ∧ k ^ 2 * m ≤ ⌊x⌋₊)) with hTdef
  have himg : Finset.image (fun p : Σ _ : ℕ, ℕ => p.1 ^ 2 * p.2) T
      = Finset.filter (fun n : ℕ => ∃ a b : ℕ, n = a ^ 2 + b ^ 2)
        (Finset.Ioc 0 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨k, m⟩, hkm, rfl⟩
      obtain ⟨hkI, hmF⟩ := Finset.mem_sigma.mp hkm
      obtain ⟨hmI, hGk, hHm, hle⟩ := Finset.mem_filter.mp hmF
      obtain ⟨hk0, hkN⟩ := Finset.mem_Ioc.mp hkI
      obtain ⟨hm0, hmN⟩ := Finset.mem_Ioc.mp hmI
      have hk0k : 0 < k := hk0
      have hm0m : 0 < m := hm0
      have hpos : 0 < k ^ 2 * m :=
        Nat.mul_pos (pow_pos hk0k 2) hm0m
      refine ⟨Finset.mem_Ioc.mpr ⟨hpos, hle⟩,
        lr_sq_mul_mem (ne_of_gt hk0k) (ne_of_gt hm0m) hHm⟩
    · rintro ⟨hnI, hsq⟩
      obtain ⟨hn0, hnN⟩ := Finset.mem_Ioc.mp hnI
      obtain ⟨k, m, hGk, hHm, hkm⟩ := lr_exists_sq_mul hn0 hsq
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (lrInd_eq_one.mp hGk).1
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (lrInd_eq_one.mp hHm).1
      have hpos : 0 < k ^ 2 * m := by
        rw [hkm]
        omega
      have hk_le : k ≤ k ^ 2 * m :=
        Nat.le_of_dvd hpos ⟨k * m, by ring⟩
      have hm_le : m ≤ k ^ 2 * m :=
        Nat.le_of_dvd hpos ⟨k ^ 2, by ring⟩
      refine ⟨⟨k, m⟩, ?_, hkm⟩
      rw [hTdef]
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨hk1, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm1, ?_⟩, hGk, hHm, ?_⟩⟩
      · exact le_trans hk_le (hkm ▸ hnN)
      · exact le_trans hm_le (hkm ▸ hnN)
      · rw [hkm]
        exact hnN
  have hinj : Set.InjOn (fun p : Σ _ : ℕ, ℕ => p.1 ^ 2 * p.2) (↑T) := by
    intro a ha b hb hab
    obtain ⟨k, m⟩ := a
    obtain ⟨k', m'⟩ := b
    have ha' := Finset.mem_coe.mp ha
    have hb' := Finset.mem_coe.mp hb
    obtain ⟨-, hGk, hHm, -⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp ha').2
    obtain ⟨-, hGk', hHm', -⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hb').2
    obtain ⟨rfl, rfl⟩ := lr_sq_mul_inj hGk hHm hGk' hHm' hab
    rfl
  have hcardT : (T.card : ℝ) = lrB x := by
    have hsigma : T.card = ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊,
        ((Finset.Ioc 0 ⌊x⌋₊).filter
          (fun m => lrG k = 1 ∧ lrH m = 1 ∧ k ^ 2 * m ≤ ⌊x⌋₊)).card := by
      rw [hTdef]
      exact Finset.card_sigma _ _
    have hlrB : lrB x
        = ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, lrG k * lrCount (x / (k : ℝ) ^ 2) := rfl
    rw [hsigma, Nat.cast_sum, hlrB]
    apply Finset.sum_congr rfl
    intro k hkI
    have hk1 : 1 ≤ k := (Finset.mem_Ioc.mp hkI).1
    by_cases hGk : lrG k = 1
    · have hfib : (Finset.Ioc 0 ⌊x⌋₊).filter
          (fun m => lrG k = 1 ∧ lrH m = 1 ∧ k ^ 2 * m ≤ ⌊x⌋₊)
          = (Finset.Ioc 0 ⌊x / (k : ℝ) ^ 2⌋₊).filter (fun m => lrH m = 1) := by
        ext m
        have hfl : ⌊x / (k : ℝ) ^ 2⌋₊ = ⌊x⌋₊ / k ^ 2 := by
          rw [← Nat.cast_pow, Nat.floor_div_natCast]
        have hiff : m ≤ ⌊x⌋₊ / k ^ 2 ↔ k ^ 2 * m ≤ ⌊x⌋₊ := by
          rw [Nat.le_div_iff_mul_le (pow_pos hk1 2), mul_comm]
        have hle : m ≤ k ^ 2 * m := Nat.le_mul_of_pos_left m (pow_pos hk1 2)
        simp only [Finset.mem_filter, Finset.mem_Ioc, hfl, hiff, hGk, true_and]
        exact ⟨fun h => ⟨⟨h.1.1, h.2.2⟩, h.2.1⟩, fun h => ⟨⟨h.1.1, hle.trans h.1.2⟩, h.2, h.1.2⟩⟩
      rw [hfib, hGk, one_mul, ← Finset.sum_boole]
      refine Finset.sum_congr rfl fun m _ => ?_
      rcases (lrInd_eq_or _ m : lrH m = 1 ∨ lrH m = 0) with h | h <;> simp [h]
    · have hGk0 : lrG k = 0 := (lrInd_eq_or _ k).resolve_left hGk
      have hfib_empty : (Finset.Ioc 0 ⌊x⌋₊).filter
          (fun m => lrG k = 1 ∧ lrH m = 1 ∧ k ^ 2 * m ≤ ⌊x⌋₊) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m _
        simp [hGk0]
      rw [hfib_empty, Finset.card_empty, Nat.cast_zero, hGk0, zero_mul]
  have h1 : (Finset.filter (fun n : ℕ => ∃ a b : ℕ, n = a ^ 2 + b ^ 2)
      (Finset.Ioc 0 ⌊x⌋₊)).card = T.card := by
    rw [← himg]
    exact Finset.card_image_of_injOn hinj
  rw [h1]
  exact hcardT

/-- The `Set.ncard` of the Wanted set is one plus the positive count. -/
private lemma lr_ncard_eq {x : ℝ} (hx : 0 ≤ x) :
    Set.ncard {m : ℕ | (m : ℝ) ≤ x ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2}
      = (Finset.filter (fun n : ℕ => ∃ a b : ℕ, n = a ^ 2 + b ^ 2)
          (Finset.Ioc 0 ⌊x⌋₊)).card + 1 := by
  have hset : {m : ℕ | (m : ℝ) ≤ x ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2}
      = ↑(insert 0 (Finset.filter (fun n : ℕ => ∃ a b : ℕ, n = a ^ 2 + b ^ 2)
          (Finset.Ioc 0 ⌊x⌋₊))) := by
    ext m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using ⟨hx, 0, 0, by simp⟩
    · simp [Nat.le_floor_iff hx, hm, hm.ne']
  rw [hset, Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp)]

/-- `lrCount` vanishes below `1`. -/
private lemma lrCount_eq_zero_of_lt_one {y : ℝ} (hy : y < 1) : lrCount y = 0 := by
  have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy
  simp [lrCount, hfl]

/-- The square-root log ratio `√(log x) / √(log (x / c))` tends to `1`. -/
private lemma lr_sqrt_ratio_tendsto (c : ℝ) (hc : 1 ≤ c) :
    Filter.Tendsto
      (fun x : ℝ => Real.sqrt (Real.log x) / Real.sqrt (Real.log (x / c)))
      Filter.atTop (nhds 1) := by
  have hc0 : (0 : ℝ) < c := lt_of_lt_of_le zero_lt_one hc
  have h0 : Filter.Tendsto (fun x : ℝ => Real.log c / Real.log x)
      Filter.atTop (nhds 0) := Real.isLittleO_const_log_atTop.tendsto_div_nhds_zero
  have hratio : Filter.Tendsto (fun x : ℝ => Real.log (x / c) / Real.log x)
      Filter.atTop (nhds 1) := by
    have heq : (fun x : ℝ => Real.log (x / c) / Real.log x) =ᶠ[Filter.atTop]
        (fun x : ℝ => 1 - Real.log c / Real.log x) := by
      filter_upwards [Filter.eventually_gt_atTop 1] with x hx1
      have hxpos : (0 : ℝ) < x := lt_trans zero_lt_one hx1
      have hlogx : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx1)
      rw [Real.log_div (ne_of_gt hxpos) (ne_of_gt hc0),
        sub_div, div_self hlogx]
    have h1 : Filter.Tendsto (fun x : ℝ => 1 - Real.log c / Real.log x)
        Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub h0
    rw [sub_zero] at h1
    exact h1.congr' heq.symm
  have hsqrt : Filter.Tendsto
      (fun x : ℝ => Real.sqrt (Real.log (x / c) / Real.log x))
      Filter.atTop (nhds 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp hratio
    rw [Real.sqrt_one] at h
    exact h
  have hinv : Filter.Tendsto
      (fun x : ℝ => (Real.sqrt (Real.log (x / c) / Real.log x))⁻¹)
      Filter.atTop (nhds 1) := by
    have h := Filter.Tendsto.inv₀ hsqrt one_ne_zero
    rwa [inv_one] at h
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (max 1 c)] with x hxc
  have hx1 : (1 : ℝ) < x := lt_of_le_of_lt (le_max_left _ _) hxc
  have hxc' : c < x := lt_of_le_of_lt (le_max_right _ _) hxc
  have hlogx : (0 : ℝ) < Real.log x := Real.log_pos hx1
  have hy1 : (1 : ℝ) < x / c := by
    rw [lt_div_iff₀ hc0]
    linarith
  have hlogy : (0 : ℝ) < Real.log (x / c) := Real.log_pos hy1
  rw [Real.sqrt_div hlogy.le, inv_div]

/-- Pointwise limit of the `k`-th summand in the `B`-sum. -/
private lemma lr_f_tendsto (k : ℕ) (hk : 1 ≤ k) (α : ℝ)
    (hH : Filter.Tendsto
      (fun x => lrCount x * Real.sqrt (Real.log x) / x)
      Filter.atTop (nhds (α / 2))) :
    Filter.Tendsto
      (fun x => lrG k * lrCount (x / (k : ℝ) ^ 2) * Real.sqrt (Real.log x) / x)
      Filter.atTop (nhds (lrG k * (α / 2) / (k : ℝ) ^ 2)) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  set c : ℝ := (k : ℝ) ^ 2 with hc
  have hcc : (0 : ℝ) < c := pow_pos hkpos 2
  have hc1 : (1 : ℝ) ≤ c := by
    rw [hc]
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hkR 2
  have h1 : Filter.Tendsto
      (fun x : ℝ => lrCount (x / c) * Real.sqrt (Real.log (x / c)) / (x / c))
      Filter.atTop (nhds (α / 2)) :=
    hH.comp (Filter.Tendsto.atTop_div_const hcc tendsto_id)
  have h2 := lr_sqrt_ratio_tendsto c hc1
  have hmul : Filter.Tendsto
      (fun x : ℝ => (lrCount (x / c) * Real.sqrt (Real.log (x / c)) / (x / c)) *
        (Real.sqrt (Real.log x) / Real.sqrt (Real.log (x / c))))
      Filter.atTop (nhds ((α / 2) * 1)) :=
    h1.mul h2
  rw [mul_one] at hmul
  have hscale : Filter.Tendsto
      (fun x : ℝ => (lrG k / c) *
        ((lrCount (x / c) * Real.sqrt (Real.log (x / c)) / (x / c)) *
        (Real.sqrt (Real.log x) / Real.sqrt (Real.log (x / c)))))
      Filter.atTop (nhds ((lrG k / c) * (α / 2))) :=
    Filter.Tendsto.const_mul _ hmul
  have e : (lrG k / c) * (α / 2) = lrG k * (α / 2) / c := by ring
  rw [e] at hscale
  refine hscale.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (max 1 c)] with x hxc
  have hx1 : (1 : ℝ) < x := lt_of_le_of_lt (le_max_left _ _) hxc
  have hxc' : c < x := lt_of_le_of_lt (le_max_right _ _) hxc
  have hxpos : (0 : ℝ) < x := by linarith
  have hypos : (0 : ℝ) < x / c := div_pos hxpos hcc
  have hy1 : (1 : ℝ) < x / c := by
    rw [lt_div_iff₀ hcc]
    linarith
  have hlogy : (0 : ℝ) < Real.log (x / c) := Real.log_pos hy1
  have hs2 : Real.sqrt (Real.log (x / c)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hlogy)
  have hyc : (x / c) ≠ 0 := ne_of_gt hypos
  have hxc0 : x ≠ 0 := ne_of_gt hxpos
  have hc0n : c ≠ 0 := ne_of_gt hcc
  field_simp

/-- Uniform bound for `lrCount y · √(log y) / y` over `y ≥ 2`. -/
private lemma lr_count_uniform_bound (α : ℝ) (hα : 0 < α)
    (hH : Filter.Tendsto
      (fun x => lrCount x * Real.sqrt (Real.log x) / x)
      Filter.atTop (nhds (α / 2))) :
    ∃ D : ℝ, 0 < D ∧
      ∀ y : ℝ, 2 ≤ y → lrCount y * Real.sqrt (Real.log y) / y ≤ D := by
  have h1 : ∀ᶠ y : ℝ in Filter.atTop,
      lrCount y * Real.sqrt (Real.log y) / y < α / 2 + 1 :=
    hH.eventually (Iio_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at h1
  obtain ⟨Y₁, hY₁⟩ := h1
  set Y₀ : ℝ := max Y₁ 2 with hY₀
  have hY₀ge : (2 : ℝ) ≤ Y₀ := le_max_right _ _
  refine ⟨max (α / 2 + 1) (Real.sqrt (Real.log Y₀)),
    lt_max_of_lt_left (show (0 : ℝ) < α / 2 + 1 by linarith),
    fun y hy => ?_⟩
  rcases le_total y Y₀ with hle | hle
  · have hypos : (0 : ℝ) < y := by linarith
    have hYpos : (0 : ℝ) < Y₀ := by linarith
    have hlog_le : Real.log y ≤ Real.log Y₀ :=
      Real.log_le_log hypos hle
    have hsq_le : Real.sqrt (Real.log y) ≤ Real.sqrt (Real.log Y₀) :=
      Real.sqrt_le_sqrt hlog_le
    have h1 : lrCount y * Real.sqrt (Real.log y)
        ≤ Real.sqrt (Real.log Y₀) * y := by
      calc lrCount y * Real.sqrt (Real.log y)
          ≤ y * Real.sqrt (Real.log y) :=
            mul_le_mul_of_nonneg_right (lrCount_le hypos.le)
              (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (Real.log Y₀) * y := by
            calc y * Real.sqrt (Real.log y)
                ≤ y * Real.sqrt (Real.log Y₀) :=
                  mul_le_mul_of_nonneg_left hsq_le hypos.le
              _ = Real.sqrt (Real.log Y₀) * y := mul_comm _ _
    have h2 : lrCount y * Real.sqrt (Real.log y) / y
        ≤ Real.sqrt (Real.log Y₀) := by
      rw [div_le_iff₀ hypos]
      linarith [h1]
    exact le_trans h2 (le_max_right _ _)
  · have hY₁le : Y₁ ≤ y := le_trans (le_max_left _ _) hle
    have hlt := hY₁ y hY₁le
    have hle2 : lrCount y * Real.sqrt (Real.log y) / y ≤ α / 2 + 1 := le_of_lt hlt
    exact le_trans hle2 (le_max_left _ _)

/-- Dominating bound for the `k`-th summand in the `B`-sum. -/
private noncomputable def lrBnd (D : ℝ) (k : ℕ) : ℝ :=
  (Real.sqrt 2 * D + 2 * Real.sqrt (Real.log k)) / (k : ℝ) ^ 2

/-- The dominating bound is summable. -/
private lemma lr_bnd_summable (D : ℝ) : Summable (lrBnd D) := by
  have h1 : Summable (fun k : ℕ => (Real.sqrt 2 * D) / (k : ℝ) ^ 2) := by
    have hs : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have he : (fun k : ℕ => (Real.sqrt 2 * D) / (k : ℝ) ^ 2)
        = (fun k : ℕ => (Real.sqrt 2 * D) * ((1 : ℝ) / (k : ℝ) ^ 2)) := by
      funext k
      ring
    rw [he]
    exact hs.mul_left _
  have h2 : Summable
      (fun k : ℕ => (2 * Real.sqrt (Real.log k)) / (k : ℝ) ^ 2) := by
    have hs : Summable
        (fun k : ℕ => (2 : ℝ) * (((k : ℝ) ^ ((3 / 2 : ℝ)))⁻¹)) :=
      ((Real.summable_nat_rpow_inv (p := (3 / 2 : ℝ))).mpr
        (by norm_num)).mul_left 2
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hs
    · apply div_nonneg _ (sq_nonneg _)
      apply mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    · by_cases hk0 : k = 0
      · subst hk0
        simp
      · have hkpos : (0 : ℝ) < (k : ℝ) :=
          by exact_mod_cast Nat.pos_of_ne_zero hk0
        have hK : (0 : ℝ) < (k : ℝ) ^ 2 := pow_pos hkpos 2
        have hR : (0 : ℝ) < (k : ℝ) ^ ((3 / 2 : ℝ)) :=
          Real.rpow_pos_of_pos hkpos _
        have hsqrt_le : Real.sqrt (Real.log k) ≤ Real.sqrt (k : ℝ) :=
          Real.sqrt_le_sqrt (Real.log_le_self hkpos.le)
        have hkey : Real.sqrt (Real.log k) * (k : ℝ) ^ ((3 / 2 : ℝ))
            ≤ (k : ℝ) ^ 2 := by
          have hle := mul_le_mul_of_nonneg_right hsqrt_le hR.le
          have eR : Real.sqrt (k : ℝ) * (k : ℝ) ^ ((3 / 2 : ℝ))
              = (k : ℝ) ^ 2 := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hkpos]
            norm_num [Real.rpow_two]
          rwa [eR] at hle
        have eR2 : (2 : ℝ) * (((k : ℝ) ^ ((3 / 2 : ℝ)))⁻¹)
            = 2 / (k : ℝ) ^ ((3 / 2 : ℝ)) :=
          (div_eq_mul_inv _ _).symm
        rw [eR2, div_le_div_iff₀ hK hR]
        have h2x := mul_le_mul_of_nonneg_left hkey (show (0 : ℝ) ≤ 2 by norm_num)
        linarith [h2x]
  have hsum : Summable (fun k : ℕ => (Real.sqrt 2 * D) / (k : ℝ) ^ 2 +
      (2 * Real.sqrt (Real.log k)) / (k : ℝ) ^ 2) := h1.add h2
  have heq : (fun k : ℕ => (Real.sqrt 2 * D) / (k : ℝ) ^ 2 +
      (2 * Real.sqrt (Real.log k)) / (k : ℝ) ^ 2) = lrBnd D := by
    funext k
    unfold lrBnd
    rw [add_div]
  rw [← heq]
  exact hsum

/-- Domination of the `B`-summands by the summable bound. -/
private lemma lr_B_dominated (D : ℝ)
    (hDb : ∀ y : ℝ, 2 ≤ y → lrCount y * Real.sqrt (Real.log y) / y ≤ D) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ k : ℕ,
      ‖lrG k * lrCount (x / (k : ℝ) ^ 2) * Real.sqrt (Real.log x) / x‖
        ≤ lrBnd D k := by
  have hDnn : (0 : ℝ) ≤ D := by
    have h2 := hDb 2 le_rfl
    have hnn : (0 : ℝ) ≤ lrCount 2 * Real.sqrt (Real.log 2) / 2 := by
      apply div_nonneg _ (by norm_num)
      exact mul_nonneg (lrCount_nonneg _) (Real.sqrt_nonneg _)
    linarith
  filter_upwards [Filter.eventually_ge_atTop 16] with x hx
  intro k
  rcases eq_or_ne k 0 with rfl | hk0
  · have hb0 : lrBnd D 0 = 0 := by
      unfold lrBnd
      norm_num
    rw [show lrG 0 = 0 from lrInd_zero _, hb0]
    simp
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hc0 : (0 : ℝ) < (k : ℝ) ^ 2 := pow_pos hkpos 2
    have hxpos : (0 : ℝ) < x := by linarith
    have hnn : (0 : ℝ)
        ≤ lrG k * lrCount (x / (k : ℝ) ^ 2) * Real.sqrt (Real.log x) / x := by
      apply div_nonneg _ hxpos.le
      apply mul_nonneg _ (Real.sqrt_nonneg _)
      exact mul_nonneg (lrInd_nonneg _ k) (lrCount_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hlogk_nn : (0 : ℝ) ≤ Real.log k := Real.log_nonneg hkR
    have hb_extra : (0 : ℝ) ≤ 2 * Real.sqrt (Real.log k) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hb_main : (0 : ℝ) ≤ Real.sqrt 2 * D :=
      mul_nonneg (Real.sqrt_nonneg _) hDnn
    have hG : lrG k * lrCount (x / (k : ℝ) ^ 2) ≤ lrCount (x / (k : ℝ) ^ 2) :=
      mul_le_of_le_one_left (lrCount_nonneg _) (lrInd_le_one _ k)
    by_cases hcase : (k : ℝ) ^ 2 ≤ Real.sqrt x
    · have hsqrt4 : (4 : ℝ) ≤ Real.sqrt x := by
        have h16 : Real.sqrt 16 ≤ Real.sqrt x :=
          Real.sqrt_le_sqrt (by linarith)
        have e16 : Real.sqrt (16 : ℝ) = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rwa [e16] at h16
      have hsqrtx_nn : (0 : ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg _
      have hy_ge : Real.sqrt x ≤ x / (k : ℝ) ^ 2 := by
        rw [le_div_iff₀ hc0]
        calc Real.sqrt x * (k : ℝ) ^ 2
            ≤ Real.sqrt x * Real.sqrt x :=
              mul_le_mul_of_nonneg_left hcase hsqrtx_nn
          _ = x := Real.mul_self_sqrt (by linarith)
      have hy2 : (2 : ℝ) ≤ x / (k : ℝ) ^ 2 := by linarith
      have hypos : (0 : ℝ) < x / (k : ℝ) ^ 2 := by linarith
      have hD := hDb _ hy2
      have hlogx_pos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
      have hlogc : Real.log ((k : ℝ) ^ 2) ≤ (1 / 2) * Real.log x := by
        have h1 : Real.log ((k : ℝ) ^ 2) ≤ Real.log (Real.sqrt x) :=
          Real.log_le_log (pow_pos hkpos 2) hcase
        have h2 : Real.log (Real.sqrt x) = (1 / 2) * Real.log x := by
          rw [Real.log_sqrt (by linarith)]
          ring
        linarith
      have hlogy : Real.log (x / (k : ℝ) ^ 2)
          = Real.log x - Real.log ((k : ℝ) ^ 2) :=
        Real.log_div (ne_of_gt hxpos) (ne_of_gt hc0)
      have hlogy_ge : (1 / 2) * Real.log x ≤ Real.log (x / (k : ℝ) ^ 2) := by
        linarith
      have hlogy_pos : (0 : ℝ) < Real.log (x / (k : ℝ) ^ 2) := by linarith
      have hratio : Real.sqrt (Real.log x)
          / Real.sqrt (Real.log (x / (k : ℝ) ^ 2)) ≤ Real.sqrt 2 := by
        have h1 : Real.log x / Real.log (x / (k : ℝ) ^ 2) ≤ 2 := by
          rw [div_le_iff₀ hlogy_pos]
          linarith
        calc Real.sqrt (Real.log x) / Real.sqrt (Real.log (x / (k : ℝ) ^ 2))
            = Real.sqrt (Real.log x / Real.log (x / (k : ℝ) ^ 2)) := by
              rw [Real.sqrt_div hlogx_pos.le]
          _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt h1
      have hHle : lrCount (x / (k : ℝ) ^ 2)
          ≤ D * (x / (k : ℝ) ^ 2)
            / Real.sqrt (Real.log (x / (k : ℝ) ^ 2)) := by
        have hspos : (0 : ℝ) < Real.sqrt (Real.log (x / (k : ℝ) ^ 2)) :=
          Real.sqrt_pos.mpr hlogy_pos
        have hD' : lrCount (x / (k : ℝ) ^ 2)
              * Real.sqrt (Real.log (x / (k : ℝ) ^ 2))
            ≤ D * (x / (k : ℝ) ^ 2) :=
          (div_le_iff₀ hypos).mp hD
        rw [le_div_iff₀ hspos]
        exact hD'
      have g1 : lrG k * lrCount (x / (k : ℝ) ^ 2)
          ≤ D * (x / (k : ℝ) ^ 2)
            / Real.sqrt (Real.log (x / (k : ℝ) ^ 2)) := hG.trans hHle
      have hspos : (0 : ℝ) < Real.sqrt (Real.log (x / (k : ℝ) ^ 2)) :=
        Real.sqrt_pos.mpr hlogy_pos
      have hxc0 : x ≠ 0 := ne_of_gt hxpos
      have hc0n : (k : ℝ) ^ 2 ≠ 0 := ne_of_gt hc0
      have hs2n : Real.sqrt (Real.log (x / (k : ℝ) ^ 2)) ≠ 0 := ne_of_gt hspos
      calc lrG k * lrCount (x / (k : ℝ) ^ 2) * Real.sqrt (Real.log x) / x
          ≤ (D * (x / (k : ℝ) ^ 2)
              / Real.sqrt (Real.log (x / (k : ℝ) ^ 2)))
              * Real.sqrt (Real.log x) / x := by
              apply div_le_div_of_nonneg_right _ hxpos.le
              exact mul_le_mul_of_nonneg_right g1 (Real.sqrt_nonneg _)
        _ = D * (Real.sqrt (Real.log x)
            / Real.sqrt (Real.log (x / (k : ℝ) ^ 2))) / (k : ℝ) ^ 2 := by
              field_simp
        _ ≤ D * Real.sqrt 2 / (k : ℝ) ^ 2 := by
              apply div_le_div_of_nonneg_right _ hc0.le
              exact mul_le_mul_of_nonneg_left hratio hDnn
        _ ≤ lrBnd D k := by
              unfold lrBnd
              apply div_le_div_of_nonneg_right _ hc0.le
              linarith [mul_comm D (Real.sqrt 2)]
    · have hlt : Real.sqrt x < (k : ℝ) ^ 2 := lt_of_not_ge hcase
      have hlogx_pos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
      have hlog_lt : Real.log x < 4 * Real.log k := by
        have h1 : Real.log (Real.sqrt x) < Real.log ((k : ℝ) ^ 2) :=
          Real.log_lt_log (Real.sqrt_pos.mpr (by linarith)) hlt
        have h2 : Real.log (Real.sqrt x) = Real.log x / 2 :=
          Real.log_sqrt (by linarith)
        have h3 : Real.log ((k : ℝ) ^ 2) = 2 * Real.log (k : ℝ) := by
          rw [Real.log_pow]
          norm_num
        linarith
      have hy_nn : (0 : ℝ) ≤ x / (k : ℝ) ^ 2 := div_nonneg hxpos.le hc0.le
      have hHle : lrCount (x / (k : ℝ) ^ 2) ≤ x / (k : ℝ) ^ 2 :=
        lrCount_le hy_nn
      have hsq_le : Real.sqrt (Real.log x)
          ≤ 2 * Real.sqrt (Real.log k) := by
        have h1 : Real.log x ≤ 4 * Real.log k := le_of_lt hlog_lt
        calc Real.sqrt (Real.log x)
            ≤ Real.sqrt (4 * Real.log k) := Real.sqrt_le_sqrt h1
          _ = 2 * Real.sqrt (Real.log k) := by
              have e4 : Real.sqrt (4 : ℝ) = 2 := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
                  Real.sqrt_sq (by norm_num)]
              rw [Real.sqrt_mul (by norm_num), e4]
      have hxc0 : x ≠ 0 := ne_of_gt hxpos
      have hc0n : (k : ℝ) ^ 2 ≠ 0 := ne_of_gt hc0
      calc lrG k * lrCount (x / (k : ℝ) ^ 2) * Real.sqrt (Real.log x) / x
          ≤ 1 * (x / (k : ℝ) ^ 2) * (2 * Real.sqrt (Real.log k)) / x := by
            apply div_le_div_of_nonneg_right _ hxpos.le
            have g1 : lrG k * lrCount (x / (k : ℝ) ^ 2)
                ≤ 1 * (x / (k : ℝ) ^ 2) := by linarith
            exact mul_le_mul g1 hsq_le (Real.sqrt_nonneg _)
              (by simpa using hy_nn)
        _ = (2 * Real.sqrt (Real.log k)) / (k : ℝ) ^ 2 := by
              field_simp
        _ ≤ lrBnd D k := by
              unfold lrBnd
              apply div_le_div_of_nonneg_right _ hc0.le
              linarith [hb_main]

/-- `B(x) · √(log x) / x` as a topological sum over `k`. -/
private lemma lr_B_tsum (x : ℝ) :
    lrB x * Real.sqrt (Real.log x) / x
      = ∑' k : ℕ, lrG k * lrCount (x / (k : ℝ) ^ 2)
        * Real.sqrt (Real.log x) / x := by
  have hvan : ∀ k : ℕ, k ∉ Finset.Ioc 0 ⌊x⌋₊ →
      lrG k * lrCount (x / (k : ℝ) ^ 2) * Real.sqrt (Real.log x) / x = 0 := by
    intro k hk
    rw [Finset.mem_Ioc, not_and] at hk
    by_cases hk0 : k = 0
    · subst hk0
      simp [lrInd_zero]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hk1pos : 0 < k := hk1
      have hkN : ⌊x⌋₊ < k := lt_of_not_ge (hk hk1pos)
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1pos
      have hc0 : (0 : ℝ) < (k : ℝ) ^ 2 := pow_pos hkpos 2
      have hkx : x < (k : ℝ) := Nat.lt_of_floor_lt hkN
      have hkk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ (by exact_mod_cast hk1) two_ne_zero
      have hlt : x / (k : ℝ) ^ 2 < 1 := by
        rw [div_lt_one hc0]
        exact lt_of_lt_of_le hkx hkk2
      have h0 : lrCount (x / (k : ℝ) ^ 2) = 0 := lrCount_eq_zero_of_lt_one hlt
      simp [h0]
  have e : (∑' k : ℕ, lrG k * lrCount (x / (k : ℝ) ^ 2)
      * Real.sqrt (Real.log x) / x)
      = ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, lrG k * lrCount (x / (k : ℝ) ^ 2)
        * Real.sqrt (Real.log x) / x :=
    tsum_eq_sum hvan
  rw [e]
  unfold lrB
  rw [Finset.sum_mul, Finset.sum_div]

/-- Summability of `lrG k / k ^ 2`. -/
private lemma lr_G_div_sq_summable :
    Summable (fun k : ℕ => lrG k / (k : ℝ) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num))
  · apply div_nonneg (lrInd_nonneg _ k)
    positivity
  · apply div_le_div_of_nonneg_right (lrInd_le_one _ k) (by positivity)

/-- The `G`-series has positive sum. -/
private lemma lr_G_div_sq_tsum_pos :
    0 < ∑' k : ℕ, lrG k / (k : ℝ) ^ 2 := by
  refine Summable.tsum_pos lr_G_div_sq_summable (fun k => ?_) 1 ?_
  · apply div_nonneg (lrInd_nonneg _ k)
    positivity
  · rw [show lrG 1 = 1 from lrInd_one _]
    norm_num

/-- Dominated convergence for the `k`-sum: `B(x) · √(log x) / x → c₀ > 0`. -/
private lemma lr_B_tendsto (α : ℝ) (hα : 0 < α)
    (hH : Filter.Tendsto (fun x => lrCount x * Real.sqrt (Real.log x) / x)
      Filter.atTop (nhds (α / 2))) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      Filter.Tendsto (fun x => lrB x * Real.sqrt (Real.log x) / x)
        Filter.atTop (nhds c₀) := by
  obtain ⟨D, hDpos, hDb⟩ := lr_count_uniform_bound α hα hH
  have hBsum := lr_bnd_summable D
  have hpt : ∀ k : ℕ, Filter.Tendsto
      (fun x => lrG k * lrCount (x / (k : ℝ) ^ 2) * Real.sqrt (Real.log x) / x)
      Filter.atTop (nhds (lrG k * (α / 2) / (k : ℝ) ^ 2)) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [lrInd_zero, zero_mul, zero_div]
      exact tendsto_const_nhds
    · exact lr_f_tendsto k (Nat.one_le_iff_ne_zero.mpr hk0) α hH
  have hdom : ∀ᶠ x : ℝ in Filter.atTop, ∀ k : ℕ,
      ‖lrG k * lrCount (x / (k : ℝ) ^ 2) * Real.sqrt (Real.log x) / x‖
        ≤ lrBnd D k :=
    lr_B_dominated D hDb
  have hlim := tendsto_tsum_of_dominated_convergence hBsum hpt hdom
  have heq : (fun x : ℝ => ∑' k : ℕ, lrG k * lrCount (x / (k : ℝ) ^ 2)
        * Real.sqrt (Real.log x) / x)
      =ᶠ[Filter.atTop] (fun x => lrB x * Real.sqrt (Real.log x) / x) := by
    filter_upwards [Filter.eventually_ge_atTop 0] with x _
    exact (lr_B_tsum x).symm
  have hlimB : Filter.Tendsto (fun x => lrB x * Real.sqrt (Real.log x) / x)
      Filter.atTop (nhds (∑' k : ℕ, lrG k * (α / 2) / (k : ℝ) ^ 2)) :=
    hlim.congr' heq
  have hS := lr_G_div_sq_tsum_pos
  have htsum_eq : (∑' k : ℕ, lrG k * (α / 2) / (k : ℝ) ^ 2)
      = (α / 2) * (∑' k : ℕ, lrG k / (k : ℝ) ^ 2) := by
    have e : ∀ k : ℕ, lrG k * (α / 2) / (k : ℝ) ^ 2
        = (α / 2) * (lrG k / (k : ℝ) ^ 2) := fun k => by ring
    simp_rw [e]
    exact tsum_mul_left
  refine ⟨(α / 2) * (∑' k : ℕ, lrG k / (k : ℝ) ^ 2),
    mul_pos (by linarith) hS, ?_⟩
  rw [← htsum_eq]
  exact hlimB

/-- `√(log x) / x` tends to `0`. -/
private lemma lr_sqrt_log_div_tendsto :
    Filter.Tendsto (fun x : ℝ => Real.sqrt (Real.log x) / x)
      Filter.atTop (nhds 0) := by
  have hlim := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [Filter.eventually_ge_atTop 0] with x hx
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 0,
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hlog
    exact div_le_div_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr hlog)) hx

@[expose] public section

/-- **Landau–Ramanujan theorem.** For real $x$, let $B(x)$ be the number of natural numbers
$m \le x$, including $m = 0$, that can be written as $m = a^2 + b^2$ with natural numbers $a$
and $b$. Then there is a constant $c_0 > 0$ such that $B(x)$ is asymptotically equivalent to
$c_0 x / \sqrt{\log x}$ as $x \to \infty$.

This only asserts the existence of some positive constant $c_0$; it does not identify $c_0$
with the Landau–Ramanujan constant (the Euler product over the primes $p \equiv 3 \pmod 4$ in
the cited result). That identification is an intentional omission relative to the source.

Source: Labib Haddad and Charles Helou,
"Representation of Integers by Near Quadratic Sequences,"
Journal of Integer Sequences 15 (2012),
`https://cs.uwaterloo.ca/journals/JIS/VOL15/Helou/helou3.tex`,
lines 483–486. Complete-source SHA-256
`5441e9d5677d97ca6a836146d5725a10a21bb1e60efa374e366cd803626cd1b1`;
exact cited span (CRLF-preserving) SHA-256
`ce727da79eee9763f20dcbafc1b04c02d719c74c58648eddb71f0e34524e91bf`.
Proof-method source (distinct from the statement source above): the proof
adapts Wirsing's mean-value method as presented in Gérald Tenenbaum,
*Introduction to Analytic and Probabilistic Number Theory*, Chapter III.4.
Concept ID: jis_dep_8a097e6d8b6de10033dfb175;
grounded candidate: jis_grounded_b8d7333e5ca6cb47b348367c;
corrected mentions/papers/proof-uses: 2/1/1.

Proves `Wanted` entry `landau_ramanujan_asymptotic`. -/
public theorem landau_ramanujan_asymptotic :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      Asymptotics.IsEquivalent (Filter.atTop : Filter ℝ)
        (fun x : ℝ =>
          ((Set.ncard {m : ℕ | (m : ℝ) ≤ x ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2} : ℕ) : ℝ))
        (fun x : ℝ => c₀ * x / Real.sqrt (Real.log x)) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := lrH, map_one' := lrInd_one _, map_mul' := lrInd_mul _,
      map_zero' := lrInd_zero _ }
  have hprime (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
      f p = if (p : ZMod 4) = 1 then 1 else 0 := by
    change lrH p = _
    rw [lrH_prime_eq hp, ← ZMod.natCast_mod p 4]
    have hodd := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left h2)
    have h : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h with h | h <;> rw [h] <;> rfl
  obtain ⟨α, hαpos, _, hH⟩ :=
    exists_tendsto_sum_of_prime_mod_four f (lrInd_nonneg _) (lrInd_le_one _) 1 isUnit_one hprime
  obtain ⟨c₀, hc₀pos, hB⟩ := lr_B_tendsto α hαpos hH
  have hcount : ∀ᶠ x : ℝ in Filter.atTop,
      ((Set.ncard {m : ℕ | (m : ℝ) ≤ x ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2} : ℕ) : ℝ)
        = lrB x + 1 := by
    filter_upwards [Filter.eventually_ge_atTop 0] with x hx
    have h1 := lr_ncard_eq hx
    have h2 := lr_twoSq_count_eq x
    rw [h1, Nat.cast_add, Nat.cast_one, h2]
  have hratio : Filter.Tendsto
      (fun x : ℝ => ((Set.ncard {m : ℕ | (m : ℝ) ≤ x ∧
        ∃ a b : ℕ, m = a ^ 2 + b ^ 2} : ℕ) : ℝ)
        / (c₀ * x / Real.sqrt (Real.log x)))
      Filter.atTop (nhds 1) := by
    have heq : (fun x : ℝ => ((Set.ncard {m : ℕ | (m : ℝ) ≤ x ∧
          ∃ a b : ℕ, m = a ^ 2 + b ^ 2} : ℕ) : ℝ)
          / (c₀ * x / Real.sqrt (Real.log x)))
        =ᶠ[Filter.atTop]
        (fun x : ℝ => (lrB x * Real.sqrt (Real.log x) / x
          + Real.sqrt (Real.log x) / x) / c₀) := by
      filter_upwards [Filter.eventually_gt_atTop 1, hcount] with x hx1 hcx
      have hlog : (0 : ℝ) < Real.log x := Real.log_pos hx1
      have hsq : Real.sqrt (Real.log x) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hlog)
      have hxx : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx1)
      have hc : c₀ ≠ 0 := ne_of_gt hc₀pos
      rw [hcx]
      field_simp
    have hB' : Filter.Tendsto
        (fun x : ℝ => lrB x * Real.sqrt (Real.log x) / x
          + Real.sqrt (Real.log x) / x)
        Filter.atTop (nhds (c₀ + 0)) :=
      hB.add lr_sqrt_log_div_tendsto
    rw [add_zero] at hB'
    have hdiv : Filter.Tendsto
        (fun x : ℝ => (lrB x * Real.sqrt (Real.log x) / x
          + Real.sqrt (Real.log x) / x) / c₀)
        Filter.atTop (nhds (c₀ / c₀)) :=
      hB'.div_const c₀
    have hc0 : c₀ ≠ 0 := ne_of_gt hc₀pos
    rw [div_self hc0] at hdiv
    exact hdiv.congr' heq.symm
  refine ⟨c₀, hc₀pos, ?_⟩
  exact Asymptotics.isEquivalent_of_tendsto_one hratio

end

end MetaMathlibExt
