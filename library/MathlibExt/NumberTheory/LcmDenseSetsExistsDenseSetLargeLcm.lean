/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import MathlibExt.NumberTheory.LcmDenseSets

import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Dense sets with unusually large least common multiples

`MetaMathlibExt.exists_dense_set_large_lcm` constructs a set with prescribed logarithmic growth
of its reciprocal sum and a uniform bound for its normalized reciprocal LCM sum. Each block uses
one large prime to place the products in a prescribed interval. The small prime factors supply the
reciprocal mass, and the divisor expansion of the gcd controls the sum across blocks.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter

section Helpers

open Finset
open scoped Topology

private noncomputable def weight (s : Finset ℕ) : ℝ := ∑ n ∈ s, (n : ℝ)⁻¹

private noncomputable def energy (s t : Finset ℕ) : ℝ :=
  ∑ n ∈ s, ∑ m ∈ t, (Nat.lcm n m : ℝ)⁻¹

private lemma weight_nonneg (s : Finset ℕ) : 0 ≤ weight s := by
  unfold weight
  positivity

private lemma weight_mono {s t : Finset ℕ} (h : s ⊆ t) : weight s ≤ weight t :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

private lemma energy_nonneg (s t : Finset ℕ) : 0 ≤ energy s t := by
  unfold energy
  positivity

private lemma energy_mono {s s' t t' : Finset ℕ} (hs : s ⊆ s') (ht : t ⊆ t') :
    energy s t ≤ energy s' t' := by
  unfold energy
  exact (sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg ht fun _ _ _ =>
    by positivity).trans (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity)

private lemma prime_energy {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    energy s s ≤ weight s ^ 2 + weight s := by
  classical
  have hterm (p q : ℕ) (hp : p ∈ s) (hq : q ∈ s) :
      (Nat.lcm p q : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ * (q : ℝ)⁻¹ + if p = q then (p : ℝ)⁻¹ else 0 := by
    by_cases he : p = q
    · subst q
      rw [Nat.lcm_self, ite_eq_left rfl]
      nlinarith [sq_nonneg ((p : ℝ)⁻¹)]
    · rw [(Nat.coprime_primes (hs p hp) (hs q hq)).mpr he |>.lcm_eq_mul, Nat.cast_mul]
      simp [he, mul_inv_rev, mul_comm]
  unfold energy weight
  calc
    _ ≤ ∑ p ∈ s, ∑ q ∈ s, ((p : ℝ)⁻¹ * (q : ℝ)⁻¹ +
        if p = q then (p : ℝ)⁻¹ else 0) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => hterm p q hp hq
    _ = _ := by
      have hd (p : ℕ) (hp : p ∈ s) :
          ∑ q ∈ s, (if p = q then (p : ℝ)⁻¹ else 0) = (p : ℝ)⁻¹ := by
        rw [sum_ite_eq, ite_eq_left hp]
      simp only [sum_add_distrib, ← mul_sum]
      rw [← sum_mul, sum_congr rfl hd, sq]

private lemma lcm_mul_of_cross_coprime {a b p q : ℕ}
    (hap : a.Coprime p) (haq : a.Coprime q) (hbp : b.Coprime p) (hbq : b.Coprime q) :
    (a * p).lcm (b * q) = a.lcm b * p.lcm q := by
  have huv : (a.lcm b).Coprime (p.lcm q) :=
    ((hap.mul_right haq).mul_left (hbp.mul_right hbq)).coprime_dvd_left
      (Nat.lcm_dvd_mul a b) |>.coprime_dvd_right (Nat.lcm_dvd_mul p q)
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd
      (Nat.mul_dvd_mul (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_left ..))
      (Nat.mul_dvd_mul (Nat.dvd_lcm_right ..) (Nat.dvd_lcm_right ..))
  · exact huv.mul_dvd_of_dvd_of_dvd
      (Nat.lcm_dvd (Nat.dvd_trans (dvd_mul_right a p) (Nat.dvd_lcm_left ..))
        (Nat.dvd_trans (dvd_mul_right b q) (Nat.dvd_lcm_right ..)))
      (Nat.lcm_dvd (Nat.dvd_trans (dvd_mul_left p a) (Nat.dvd_lcm_left ..))
        (Nat.dvd_trans (dvd_mul_left q b) (Nat.dvd_lcm_right ..)))

private def productSet (s t : Finset ℕ) : Finset ℕ :=
  (s ×ˢ t).image fun z => z.1 * z.2

private lemma productSet_inj {s t : Finset ℕ} (hs : ∀ a ∈ s, 0 < a)
    (hc : ∀ a ∈ s, ∀ p ∈ t, a.Coprime p) :
    Set.InjOn (fun z : ℕ × ℕ => z.1 * z.2) (↑(s ×ˢ t) : Set (ℕ × ℕ)) := by
  rintro ⟨a, p⟩ h₁ ⟨b, q⟩ h₂ he
  obtain ⟨ha, hp⟩ := mem_product.mp h₁
  obtain ⟨hb, hq⟩ := mem_product.mp h₂
  change a * p = b * q at he
  have hab : a ∣ b := (hc a ha q hq).dvd_of_dvd_mul_right (he ▸ dvd_mul_right a p)
  have hba : b ∣ a := (hc b hb p hp).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right b q)
  have e := Nat.dvd_antisymm hab hba
  have : p = q := Nat.eq_of_mul_eq_mul_left (hs a ha) (e.symm ▸ he)
  exact Prod.ext e this

private lemma weight_productSet {s t : Finset ℕ} (hs : ∀ a ∈ s, 0 < a)
    (hc : ∀ a ∈ s, ∀ p ∈ t, a.Coprime p) :
    weight (productSet s t) = weight s * weight t := by
  unfold weight productSet
  rw [sum_image (productSet_inj hs hc)]
  simp only [sum_product, Nat.cast_mul, mul_inv_rev, ← sum_mul, ← mul_sum]
  rw [mul_comm]

private lemma energy_productSet {s t : Finset ℕ} (hs : ∀ a ∈ s, 0 < a)
    (hc : ∀ a ∈ s, ∀ p ∈ t, a.Coprime p) :
    energy (productSet s t) (productSet s t) = energy s s * energy t t := by
  unfold energy productSet
  rw [sum_image (productSet_inj hs hc)]
  simp_rw [sum_image (productSet_inj hs hc), sum_product]
  calc
    _ = ∑ a ∈ s, ∑ p ∈ t, ∑ b ∈ s, ∑ q ∈ t,
        (Nat.lcm a b : ℝ)⁻¹ * (Nat.lcm p q : ℝ)⁻¹ := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun p hp =>
        sum_congr rfl fun b hb => sum_congr rfl fun q hq => ?_
      rw [lcm_mul_of_cross_coprime (hc a ha p hp) (hc a ha q hq)
        (hc b hb p hp) (hc b hb q hq), Nat.cast_mul, mul_inv_rev, mul_comm]
    _ = _ := by
      simp_rw [← mul_sum]
      conv_lhs =>
        enter [2, a]
        rw [sum_comm]
      simp_rw [← mul_sum, ← sum_mul]

private lemma exists_weight_subset (s : Finset ℕ) {u : ℝ} (hu : 0 ≤ u)
    (h : u ≤ weight s) : ∃ t ⊆ s, u ≤ weight t ∧ weight t ≤ u + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨∅, Subset.rfl, h, by simpa [weight] using (show 0 ≤ u + 1 by linarith)⟩
  | @insert a s ha ih =>
    by_cases h' : u ≤ weight s
    · obtain ⟨t, ht, hl, hh⟩ := ih h'
      exact ⟨t, ht.trans (subset_insert _ _), hl, hh⟩
    · refine ⟨insert a s, Subset.rfl, h, ?_⟩
      have hi : (a : ℝ)⁻¹ ≤ 1 := by
        cases a with
        | zero => simp
        | succ a => apply inv_le_one_of_one_le₀; exact_mod_cast Nat.succ_pos a
      unfold weight at *
      rw [sum_insert ha]
      linarith

-- Disjoint prime pools give independent factors in both finite sums.
private lemma exists_prime_product (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (m : ℕ) (u : ℝ) (hu : 0 < u) (h : m * (u + 1) ≤ weight P) :
    ∃ B : Finset ℕ,
      (∀ n ∈ B, 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ P) ∧
      (∀ (R : ℝ), 1 ≤ R → (∀ p ∈ P, (p : ℝ) ≤ R) → ∀ n ∈ B, (n : ℝ) ≤ R ^ m) ∧
      u ^ m ≤ weight B ∧ weight B ≤ (u + 1) ^ m ∧
      energy B B ≤ (1 + 1 / u) ^ m * weight B ^ 2 := by
  classical
  induction m generalizing P with
  | zero =>
    refine ⟨{1}, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [mem_singleton]
      rintro n rfl
      exact ⟨by decide, fun p hp hd => (hp.ne_one (Nat.dvd_one.mp hd)).elim⟩
    · simp
    · simp [weight]
    · simp [weight]
    · simp [energy, weight]
  | succ m ih =>
    have hPu : u ≤ weight P := by
      push_cast at h
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hu.le]
    obtain ⟨Q, hQP, hQl, hQu⟩ := exists_weight_subset P hu.le hPu
    have hrem : (m : ℝ) * (u + 1) ≤ weight (P \ Q) := by
      have hsplit : weight (P \ Q) + weight Q = weight P := sum_sdiff hQP
      push_cast at h
      linarith
    obtain ⟨B, hB, hR, hBl, hBu, hBE⟩ :=
      ih (P \ Q) (fun p hp => hP p (mem_sdiff.mp hp).1) hrem
    have hc : ∀ n ∈ B, ∀ p ∈ Q, n.Coprime p := by
      intro n hn p hp
      apply Nat.Coprime.symm
      apply ((hP p (hQP hp)).coprime_iff_not_dvd).mpr
      intro hd
      exact (mem_sdiff.mp ((hB n hn).2 p (hP p (hQP hp)) hd)).2 hp
    have hpos (n : ℕ) (hn : n ∈ B) := (hB n hn).1
    have hw := weight_productSet hpos hc
    have he := energy_productSet hpos hc
    refine ⟨productSet B Q, ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn
      obtain ⟨⟨b, p⟩, hbp, rfl⟩ := mem_image.mp hn
      obtain ⟨hb, hp⟩ := mem_product.mp hbp
      refine ⟨Nat.mul_pos (hpos _ hb) (hP _ (hQP hp)).pos, fun q hq hd => ?_⟩
      rcases hq.dvd_mul.mp hd with hd | hd
      · exact (mem_sdiff.mp ((hB b hb).2 q hq hd)).1
      · exact (Nat.prime_dvd_prime_iff_eq hq (hP p (hQP hp))).mp hd ▸ hQP hp
    · intro R hR₁ hRP n hn
      obtain ⟨⟨b, p⟩, hbp, rfl⟩ := mem_image.mp hn
      obtain ⟨hb, hp⟩ := mem_product.mp hbp
      rw [Nat.cast_mul, pow_succ]
      exact mul_le_mul (hR R hR₁ (fun q hq => hRP q (mem_sdiff.mp hq).1) b hb)
        (hRP p (hQP hp)) (Nat.cast_nonneg _) (by positivity)
    · rw [hw, pow_succ]
      exact mul_le_mul hBl hQl hu.le (weight_nonneg _)
    · rw [hw, pow_succ]
      exact mul_le_mul hBu hQu (weight_nonneg _) (by positivity)
    · rw [he, hw, pow_succ, mul_pow]
      have hQ : energy Q Q ≤ (1 + 1 / u) * weight Q ^ 2 := by
        refine (prime_energy fun p hp => hP p (hQP hp)).trans ?_
        have hmul := mul_le_mul_of_nonneg_right hQl (weight_nonneg Q)
        field_simp
        nlinarith
      calc
        _ ≤ ((1 + 1 / u) ^ m * weight B ^ 2) * ((1 + 1 / u) * weight Q ^ 2) :=
          mul_le_mul hBE hQ (energy_nonneg _ _) (by positivity)
        _ = _ := by ring

private noncomputable def cutoff (t : ℝ) : ℝ := Real.exp (Real.exp t)

private lemma cutoff_mono : StrictMono cutoff :=
  Real.exp_strictMono.comp Real.exp_strictMono

private lemma cutoff_pos (t : ℝ) : 0 < cutoff t := Real.exp_pos _

private lemma tendsto_cutoff : Tendsto cutoff atTop atTop :=
  Real.tendsto_exp_atTop.comp Real.tendsto_exp_atTop

private noncomputable def primesBetween (y z : ℝ) : Finset ℕ :=
  (⌊z⌋₊ : ℕ).primesLE \ (⌊y⌋₊ : ℕ).primesLE

private lemma mem_primesBetween {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) {p : ℕ} :
    p ∈ primesBetween y z ↔ p.Prime ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z := by
  constructor
  · intro hp
    obtain ⟨hpz, hpy⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpz, hpr⟩ := Nat.mem_primesLE.mp hpz
    refine ⟨hpr, lt_of_not_ge ?_, (Nat.le_floor_iff hz).mp hpz⟩
    exact fun hle => hpy (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hy).mpr hle, hpr⟩)
  · rintro ⟨hpr, hpy, hpz⟩
    exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hz).mpr hpz, hpr⟩,
      fun hp => hpy.not_ge ((Nat.le_floor_iff hy).mp (Nat.mem_primesLE.mp hp).1)⟩

private lemma weight_primesBetween_add {x y z : ℝ} (h₀ : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    weight (primesBetween x y) + weight (primesBetween y z) =
      weight (primesBetween x z) := by
  have hy := h₀.trans hxy
  have hz := hy.trans hyz
  have hd : Disjoint (primesBetween x y) (primesBetween y z) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact ((mem_primesBetween hy hz).mp hq).2.1.not_ge
      ((mem_primesBetween h₀ hy).mp hp).2.2
  have hu : primesBetween x y ∪ primesBetween y z = primesBetween x z := by
    ext p
    simp only [mem_union, mem_primesBetween h₀ hy, mem_primesBetween hy hz,
      mem_primesBetween h₀ hz]
    constructor
    · rintro (⟨hp, hx, hy'⟩ | ⟨hp, hy', hz'⟩)
      · exact ⟨hp, hx, hy'.trans hyz⟩
      · exact ⟨hp, hxy.trans_lt hy', hz'⟩
    · rintro ⟨hp, hx, hz'⟩
      by_cases hy' : (p : ℝ) ≤ y
      · exact Or.inl ⟨hp, hx, hy'⟩
      · exact Or.inr ⟨hp, lt_of_not_ge hy', hz'⟩
  simpa only [weight, hu] using
    (sum_union hd (f := fun n : ℕ => (n : ℝ)⁻¹)).symm

private noncomputable def logWeight (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, Real.log p / (p : ℝ)

-- The divisor expansion of the log factorial bounds the logarithmically weighted prime sum.
private lemma logWeight_bounds :
    ∃ D : ℝ, ∀ x : ℝ, 2 ≤ x →
      Real.log x - D ≤ logWeight (⌊x⌋₊ : ℕ).primesLE ∧
      logWeight (⌊x⌋₊ : ℕ).primesLE ≤ 2 * Real.log x := by
  classical
  open ArithmeticFunction in
  have hnat : ∃ D₀ : ℝ, ∀ N : ℕ, 0 < N →
      Real.log N - D₀ ≤ logWeight N.primesLE ∧ logWeight N.primesLE ≤ 2 * Real.log N := by
    let vM := vonMangoldt
    let err (n : ℕ) := (if n.Prime then 0 else vM n) / (n : ℝ)
    have herr : Summable err := by
      have h := vonMangoldt.summable_residueClass_non_primes_div (1 : ZMod 1)
      simpa only [err, vM, vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq,
        Subsingleton.elim (_ : ZMod 1) 1, ite_true] using h
    have herr₀ (n : ℕ) : 0 ≤ err n := by
      dsimp [err, vM]
      split_ifs <;> positivity
    refine ⟨1 + ∑' n, err n, fun N hN => ?_⟩
    let V := ∑ n ∈ Ioc 0 N, vM n / (n : ℝ)
    have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsplit : V = logWeight N.primesLE + ∑ n ∈ Ioc 0 N, err n := by
      rw [logWeight, Nat.primesLE_eq_filter_Ioc_zero, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      by_cases hn : n.Prime <;> simp [hn, err, vM, vonMangoldt_apply_prime]
    have hf : ∑ n ∈ Ioc 0 N, vM n * (N / n : ℕ) = ∑ n ∈ Ioc 0 N, Real.log n := by
      rw [← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
      rfl
    have hterm (n : ℕ) (hn : n ∈ Ioc 0 N) :
        vM n * (N / n : ℕ) ≤ (N : ℝ) * (vM n / n) ∧
        (N : ℝ) * (vM n / n) ≤ 2 * (vM n * (N / n : ℕ)) := by
      obtain ⟨hn₀, hnN⟩ := mem_Ioc.mp hn
      have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
      have hfloor := Nat.div_mul_le_self N n
      have hdouble : N ≤ 2 * (N / n * n) := by
        rw [Nat.mul_comm (N / n) n]
        have h₁ := Nat.mod_add_div N n
        have h₂ := Nat.mod_lt N hn₀
        have h₃ := Nat.mul_le_mul_left n (Nat.div_pos hnN hn₀)
        simp only [Nat.mul_one] at h₃
        omega
      have hl : 0 ≤ vM n := vonMangoldt_nonneg
      constructor
      · rw [← mul_div_assoc, le_div_iff₀ hnr]
        nlinarith only [mul_le_mul_of_nonneg_left (by exact_mod_cast hfloor :
          (↑(N / n) : ℝ) * n ≤ N) hl]
      · rw [← mul_div_assoc, div_le_iff₀ hnr]
        nlinarith only [mul_le_mul_of_nonneg_left (by exact_mod_cast hdouble :
          (N : ℝ) ≤ 2 * ((↑(N / n) : ℝ) * n)) hl]
    have hlowSum := sum_le_sum fun n hn => (hterm n hn).1
    have hhighSum := sum_le_sum fun n hn => (hterm n hn).2
    rw [hf, ← mul_sum] at hlowSum
    rw [← mul_sum, ← mul_sum, hf] at hhighSum
    have hL := Real.le_sum_log_nat N
    have hU : ∑ n ∈ Ioc 0 N, Real.log n ≤ (N : ℝ) * Real.log N := by
      calc
        _ ≤ ∑ _n ∈ Ioc 0 N, Real.log N :=
          sum_le_sum fun n hn => Real.log_le_log (Nat.cast_pos.mpr (mem_Ioc.mp hn).1)
            (Nat.cast_le.mpr (mem_Ioc.mp hn).2)
        _ = _ := by simp
    have hlow : Real.log N - 1 ≤ V := by
      apply le_of_mul_le_mul_left _ hN'
      change _ ≤ (N : ℝ) * V at hlowSum
      nlinarith only [hL, hlowSum]
    have hhigh : V ≤ 2 * Real.log N := by
      apply le_of_mul_le_mul_left _ hN'
      change (N : ℝ) * V ≤ _ at hhighSum
      nlinarith only [hhighSum, hU]
    rw [hsplit] at hlow hhigh
    exact ⟨by linarith [herr.sum_le_tsum (Ioc 0 N) (fun n _ => herr₀ n)],
      by linarith [sum_nonneg (s := Ioc 0 N) (fun n _ => herr₀ n)]⟩
  obtain ⟨D₀, hD₀⟩ := hnat
  refine ⟨D₀ + Real.log 2, fun x hx => ?_⟩
  let N := ⌊x⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hl₀ : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hl₁ : x ≤ 2 * (N : ℝ) := by
    have h := Nat.lt_floor_add_one x
    have h' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    change x < (N : ℝ) + 1 at h
    linarith
  have h := hD₀ N hN
  have hlog := Real.log_le_log (by linarith : 0 < x) hl₁
  rw [Real.log_mul (by norm_num) hN₀.ne'] at hlog
  exact ⟨by linarith [h.1], by linarith [h.2, Real.log_le_log hN₀ hl₀]⟩

private lemma logWeight_between_le {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    logWeight (primesBetween y z) ≤ Real.log z * weight (primesBetween y z) := by
  rw [logWeight, weight, mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp, _, hpz⟩ := (mem_primesBetween hy hz).mp hp
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hp.pos) hpz)
    (Nat.cast_nonneg _)

-- A fixed-width interval on the double-logarithmic scale has positive reciprocal mass.
private lemma eventually_weight_primesBetween :
    ∀ᶠ t in atTop, (1 : ℝ) / 4 ≤
      weight (primesBetween (cutoff t) (cutoff (t + Real.log 4))) := by
  obtain ⟨D, hD⟩ := logWeight_bounds
  let d := Real.log 4
  have hd : 0 ≤ d := Real.log_nonneg (by norm_num)
  filter_upwards [tendsto_cutoff.eventually (eventually_ge_atTop 2),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop D)] with t ht hD'
  let y := cutoff t
  let z := cutoff (t + d)
  have hyz : y ≤ z := cutoff_mono.monotone (le_add_of_nonneg_right hd)
  have hsub : (⌊y⌋₊ : ℕ).primesLE ⊆ (⌊z⌋₊ : ℕ).primesLE :=
    Nat.primesLE_mono (Nat.floor_mono hyz)
  have hsplit : logWeight (primesBetween y z) + logWeight (⌊y⌋₊ : ℕ).primesLE =
      logWeight (⌊z⌋₊ : ℕ).primesLE := sum_sdiff hsub
  have hylog : Real.log y = Real.exp t := Real.log_exp _
  have hzlog : Real.log z = 4 * Real.exp t := by
    dsimp only [z, cutoff, d]
    rw [Real.log_exp, Real.exp_add, Real.exp_log (by norm_num), mul_comm]
  have hupper := logWeight_between_le (y := y) (z := z) (cutoff_pos _).le (cutoff_pos _).le
  have hlo := (hD z (ht.trans hyz)).1
  have hhi := (hD y ht).2
  rw [hzlog] at hlo hupper
  rw [hylog] at hhi
  apply le_of_mul_le_mul_left (a := Real.exp t) _ (Real.exp_pos t)
  change _ ≤ Real.exp t * weight (primesBetween y z)
  linarith only [hsplit, hlo, hhi, hupper, hD']

private lemma weight_primesBetween_lower :
    ∃ T : ℝ, ∀ u v : ℝ, T ≤ u → u ≤ v →
      (v - u) / 8 - 1 / 4 ≤ weight (primesBetween (cutoff u) (cutoff v)) := by
  let d : ℝ := Real.log 4
  have hd : 0 < d := Real.log_pos (by norm_num)
  have hd₂ : d ≤ 2 := by
    dsimp [d]
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  obtain ⟨T, hT⟩ := eventually_atTop.mp eventually_weight_primesBetween
  refine ⟨T, fun u v hu huv => ?_⟩
  have hn (n : ℕ) :
      n * (1 / 4 : ℝ) ≤ weight (primesBetween (cutoff u) (cutoff (u + n * d))) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact weight_nonneg _
    | succ n ih =>
      let w := u + (n : ℝ) * d
      have huw : u ≤ w := le_add_of_nonneg_right (by positivity)
      have h := hT w (hu.trans huw)
      have he := weight_primesBetween_add (cutoff_pos u).le (cutoff_mono.monotone huw)
        (cutoff_mono.monotone (le_add_of_nonneg_right hd.le))
      have harg : u + (↑(n + 1) : ℝ) * d = w + d := by push_cast; dsimp [w]; ring
      rw [harg]
      push_cast
      linarith
  let n := ⌊(v - u) / d⌋₊
  have hnon : 0 ≤ (v - u) / d := div_nonneg (sub_nonneg.mpr huv) hd.le
  have hn₁ := (le_div_iff₀ hd).mp (Nat.floor_le hnon)
  have hn₂ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((v - u) / d))
  have he : u + (n : ℝ) * d ≤ v := by linarith
  have hsub : primesBetween (cutoff u) (cutoff (u + n * d)) ⊆
      primesBetween (cutoff u) (cutoff v) := by
    intro p hp
    obtain ⟨hp, hpu, hpb⟩ := (mem_primesBetween (cutoff_pos _).le (cutoff_pos _).le).mp hp
    exact (mem_primesBetween (cutoff_pos _).le (cutoff_pos _).le).mpr
      ⟨hp, hpu, hpb.trans (cutoff_mono.monotone he)⟩
  have hlast := (hn n).trans (weight_mono hsub)
  dsimp [n] at hlast
  have hd' := mul_le_mul_of_nonneg_left hd₂ (by positivity : 0 ≤ (n : ℝ) + 1)
  dsimp [n] at hd'
  nlinarith only [hn₂, hlast, hd']

-- The divisor identity for the gcd expresses the reciprocal LCM kernel as an inner product.
private lemma energy_inner (s t : Finset ℕ) (M : ℕ)
    (hs : ∀ n ∈ s, 0 < n ∧ n ≤ M) (ht : ∀ n ∈ t, 0 < n) :
    energy s t =
      ∑ d ∈ range (M + 1),
        (Real.sqrt d.totient * ∑ n ∈ s, if d ∣ n then (n : ℝ)⁻¹ else 0) *
        (Real.sqrt d.totient * ∑ n ∈ t, if d ∣ n then (n : ℝ)⁻¹ else 0) := by
  have hk (n m : ℕ) (hn : n ∈ s) (hm : m ∈ t) :
      (n.lcm m : ℝ)⁻¹ = ∑ d ∈ range (M + 1),
        (Real.sqrt d.totient * (if d ∣ n then (n : ℝ)⁻¹ else 0)) *
        (Real.sqrt d.totient * (if d ∣ m then (m : ℝ)⁻¹ else 0)) := by
    have hg : (n.gcd m : ℝ) = ∑ d ∈ range (M + 1) with d ∣ n.gcd m, (d.totient : ℝ) := by
      have h₀ := Nat.sum_totient' (n.gcd m)
      have he : ((range (M + 1)).filter (fun d => d ∣ n.gcd m)) =
          ((range (n.gcd m + 1)).filter (fun d => d ∣ n.gcd m)) := by
        have hgn : n.gcd m ≤ M := (Nat.gcd_le_left m (hs n hn).1).trans (hs n hn).2
        have hgp : 0 < n.gcd m := Nat.gcd_pos_of_pos_left _ (hs n hn).1
        ext d
        simp only [mem_filter, mem_range]
        exact ⟨fun ⟨_, h⟩ => ⟨by have := Nat.le_of_dvd hgp h; omega, h⟩,
          fun ⟨h, hd⟩ => ⟨by omega, hd⟩⟩
      rw [he]
      exact_mod_cast h₀.symm
    have hmul : (n.gcd m : ℝ) * (n.lcm m : ℝ) = (n : ℝ) * m := by
      exact_mod_cast Nat.gcd_mul_lcm n m
    have hinv : (n.lcm m : ℝ)⁻¹ = (n.gcd m : ℝ) * ((n : ℝ)⁻¹ * (m : ℝ)⁻¹) := by
      have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hs n hn).1.ne'
      have hm₀ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ht m hm).ne'
      have hl₀ : (n.lcm m : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero (hs n hn).1.ne' (ht m hm).ne')
      field_simp
      nlinarith
    rw [hinv, hg, sum_filter, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    simp only [Nat.dvd_gcd_iff]
    by_cases hd : d ∣ n
    · by_cases he : d ∣ m
      · simp only [hd, he, and_self, ite_true]
        rw [← mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · simp [hd, he]
    · simp [hd]
  unfold energy
  simp_rw [sum_congr rfl fun n hn => sum_congr rfl fun m hm => hk n m hn hm]
  conv_lhs =>
    enter [2, n]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  calc
    _ = (∑ n ∈ s, Real.sqrt d.totient * (if d ∣ n then (n : ℝ)⁻¹ else 0)) *
        (∑ n ∈ t, Real.sqrt d.totient * (if d ∣ n then (n : ℝ)⁻¹ else 0)) :=
      (sum_mul_sum _ _ _ _).symm
    _ = _ := by simp only [mul_sum]

private lemma energy_cauchy (s t : Finset ℕ) (hs : ∀ n ∈ s, 0 < n)
    (ht : ∀ n ∈ t, 0 < n) :
    energy s t ≤ Real.sqrt (energy s s) * Real.sqrt (energy t t) := by
  let M := max (s.sup id) (t.sup id)
  have hs' (n : ℕ) (hn : n ∈ s) : 0 < n ∧ n ≤ M :=
    ⟨hs n hn, (le_sup (f := id) hn).trans (le_max_left _ _)⟩
  have ht' (n : ℕ) (hn : n ∈ t) : 0 < n ∧ n ≤ M :=
    ⟨ht n hn, (le_sup (f := id) hn).trans (le_max_right _ _)⟩
  rw [energy_inner s t M hs' ht, energy_inner s s M hs' hs, energy_inner t t M ht' ht]
  simpa only [pow_two] using Real.sum_mul_le_sqrt_mul_sqrt (range (M + 1))
    (fun d => Real.sqrt d.totient * ∑ n ∈ s, if d ∣ n then (n : ℝ)⁻¹ else 0)
    (fun d => Real.sqrt d.totient * ∑ n ∈ t, if d ∣ n then (n : ℝ)⁻¹ else 0)

private lemma sum_biUnion_le {I : Finset ℕ} {B : ℕ → Finset ℕ}
    {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ I.biUnion B, f n ≤ ∑ i ∈ I, ∑ n ∈ B i, f n := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have he := sum_union_inter (s₁ := B a) (s₂ := I.biUnion B) (f := f)
    have hn : 0 ≤ ∑ n ∈ B a ∩ I.biUnion B, f n := sum_nonneg fun n _ => hf n
    linarith

private lemma energy_biUnion_le {I : Finset ℕ} {B : ℕ → Finset ℕ}
    (hB : ∀ i ∈ I, ∀ n ∈ B i, 0 < n) :
    energy (I.biUnion B) (I.biUnion B) ≤ (∑ i ∈ I, Real.sqrt (energy (B i) (B i))) ^ 2 := by
  classical
  unfold energy at ⊢
  calc
    _ ≤ ∑ i ∈ I, ∑ n ∈ B i, ∑ m ∈ I.biUnion B, (Nat.lcm n m : ℝ)⁻¹ :=
      sum_biUnion_le fun _ => by positivity
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, energy (B i) (B j) := by
      refine sum_le_sum fun i _ => ?_
      unfold energy
      calc
        _ ≤ ∑ n ∈ B i, ∑ j ∈ I, ∑ m ∈ B j, (Nat.lcm n m : ℝ)⁻¹ :=
          sum_le_sum fun _ _ => sum_biUnion_le fun _ => by positivity
        _ = _ := sum_comm
    _ ≤ _ := by
      rw [sq, sum_mul]
      simp_rw [mul_sum]
      exact sum_le_sum fun i hi => sum_le_sum fun j hj => energy_cauchy _ _ (hB i hi) (hB j hj)

private lemma weight_biUnion_le {I : Finset ℕ} {B : ℕ → Finset ℕ} :
    weight (I.biUnion B) ≤ ∑ i ∈ I, weight (B i) := by
  unfold weight
  exact sum_biUnion_le fun _ => by positivity

private lemma sqrt_cutoff (t : ℝ) : Real.sqrt (cutoff t) = cutoff (t - Real.log 2) := by
  apply Real.log_injOn_pos (Real.sqrt_pos.2 (cutoff_pos t)) (cutoff_pos _)
  rw [Real.sqrt_eq_rpow, Real.log_rpow (cutoff_pos _)]
  unfold cutoff
  rw [Real.log_exp, Real.log_exp, Real.exp_sub, Real.exp_log (by norm_num)]
  ring

private lemma cutoff_one_lt (t : ℝ) : 1 < cutoff t :=
  Real.one_lt_exp_iff.mpr (Real.exp_pos _)

private lemma pow_cutoff_le_sqrt {k : ℕ} {t : ℝ} (h : 2 * (k : ℝ) ≤ Real.exp (t / 2)) :
    cutoff (t / 2) ^ k ≤ Real.sqrt (cutoff t) := by
  rw [sqrt_cutoff]
  unfold cutoff
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Real.exp_sub, Real.exp_log (by norm_num)]
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (t / 2)).le
  rw [← Real.exp_add] at hh
  rw [show t / 2 + t / 2 = t by ring] at hh
  linarith

private lemma energy_factor_le {u : ℝ} (hu : 0 < u) (k : ℕ) :
    (1 + 1 / u) ^ k ≤ Real.exp ((k : ℝ) / u) := by
  rw [show (k : ℝ) / u = (k : ℝ) * (1 / u) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / u)]) k

private lemma pow_add_one_le {u : ℝ} (hu : 0 < u) (k : ℕ) :
    (u + 1) ^ k ≤ Real.exp ((k : ℝ) / u) * u ^ k := by
  have he : u + 1 = (1 + 1 / u) * u := by field_simp
  rw [he, mul_pow]
  exact mul_le_mul_of_nonneg_right (energy_factor_le hu k) (by positivity)

private noncomputable def clip (B : Finset ℕ) (x : ℝ) : Finset ℕ :=
  open Classical in B.filter fun n => (n : ℝ) ≤ x

private lemma mem_clip {B : Finset ℕ} {x : ℝ} {n : ℕ} :
    n ∈ clip B x ↔ n ∈ B ∧ (n : ℝ) ≤ x := by
  classical
  simp [clip]

private lemma clip_subset (B : Finset ℕ) (x : ℝ) : clip B x ⊆ B :=
  fun _ hn => (mem_clip.mp hn).1

private noncomputable def smallWeight (a : ℝ) (k : ℕ) : ℝ := (a * k) ^ k

private noncomputable def fullWeight (a : ℝ) (k : ℕ) : ℝ := smallWeight a k * (a * k)

private lemma smallWeight_succ {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 0 < k) :
    smallWeight a (k + 1) ≤ (2 * Real.exp 1) * fullWeight a k := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hb : a * ((k : ℝ) + 1) = (1 + 1 / (k : ℝ)) * (a * k) := by field_simp
  have hpow : (a * ((k : ℝ) + 1)) ^ k ≤ Real.exp 1 * (a * k) ^ k := by
    rw [hb, mul_pow]
    have h := energy_factor_le hk' k
    rw [div_self hk'.ne'] at h
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have ha' : a * ((k : ℝ) + 1) ≤ 2 * (a * k) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  unfold fullWeight smallWeight
  rw [pow_succ, Nat.cast_succ]
  calc
    _ ≤ (Real.exp 1 * (a * k) ^ k) * (2 * (a * k)) :=
      mul_le_mul hpow ha' (by positivity) (by positivity)
    _ = _ := by ring

private lemma fullWeight_step {a : ℝ} (ha : 0 < a) (k : ℕ) (hk : 2 ≤ a * k) :
    2 * fullWeight a k ≤ fullWeight a (k + 1) := by
  have hle : a * (k : ℝ) ≤ a * (↑(k + 1) : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ _)) ha.le
  have hnon : 0 ≤ a * (k : ℝ) := by positivity
  unfold fullWeight smallWeight
  rw [pow_succ]
  have h₁ := mul_le_mul (pow_le_pow_left₀ hnon hle k) hle hnon (by positivity)
  have h₂ := mul_le_mul (hk.trans hle) h₁ (by positivity) (by positivity)
  nlinarith only [h₂]

private lemma weight_clip_prime_le {Q : Finset ℕ} {x : ℝ} (hx : 1 < Real.sqrt x)
    (hQ : ∀ p ∈ Q, p.Prime) :
    weight (clip Q x) ≤ weight (clip Q (Real.sqrt x)) + 16 := by
  classical
  have hx₁ : 1 ≤ x := by
    have hnon := Real.sqrt_nonneg x
    have hs := Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mp (zero_lt_one.trans hx)))
    nlinarith
  have hs : Real.sqrt x ≤ x := by
    have he := Real.sq_sqrt (zero_le_one.trans hx₁)
    nlinarith
  have hsub : clip Q (Real.sqrt x) ⊆ clip Q x := fun p hp =>
    mem_clip.mpr ⟨(mem_clip.mp hp).1, (mem_clip.mp hp).2.trans hs⟩
  have hd : clip Q x \ clip Q (Real.sqrt x) ⊆ primesBetween (Real.sqrt x) x := by
    intro p hp
    obtain ⟨hpx, hpy⟩ := mem_sdiff.mp hp
    exact (mem_primesBetween (Real.sqrt_nonneg x) (zero_le_one.trans hx₁)).mpr
      ⟨hQ p (mem_clip.mp hpx).1, lt_of_not_ge fun h => hpy (mem_clip.mpr
        ⟨(mem_clip.mp hpx).1, h⟩), (mem_clip.mp hpx).2⟩
  have hlog : Real.log (Real.sqrt x) = (1 / 2) * Real.log x := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (zero_lt_one.trans_le hx₁)]
  have hx₂ : (2 : ℝ) ≤ x ∨ x ≤ 2 := le_total 2 x
  have hb : weight (primesBetween (Real.sqrt x) x) ≤ 4 := by
    rcases hx₂ with hx₂ | hx₂
    · obtain ⟨D, hD⟩ := logWeight_bounds
      have hl : 0 < Real.log x := Real.log_pos (by linarith)
      have hu : logWeight (primesBetween (Real.sqrt x) x) ≤ 2 * Real.log x := by
        refine (sum_le_sum_of_subset_of_nonneg sdiff_subset
          (fun p hp _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))).trans
          (hD x hx₂).2
      have hlo : Real.log (Real.sqrt x) * weight (primesBetween (Real.sqrt x) x) ≤
          logWeight (primesBetween (Real.sqrt x) x) := by
        rw [weight, logWeight, mul_sum]
        refine sum_le_sum fun p hp => ?_
        obtain ⟨_, hp, _⟩ := (mem_primesBetween (Real.sqrt_nonneg x)
          (zero_le_one.trans hx₁)).mp hp
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (zero_lt_one.trans hx) hp.le) (Nat.cast_nonneg _)
      rw [hlog] at hlo
      apply le_of_mul_le_mul_left (a := Real.log x) _ hl
      linarith only [hlo, hu]
    · have hsingleton : primesBetween (Real.sqrt x) x ⊆ {2} := by
        intro p hp
        obtain ⟨hp, _, hpx⟩ := (mem_primesBetween (Real.sqrt_nonneg x)
          (zero_le_one.trans hx₁)).mp hp
        have hp₂ : p ≤ 2 := by exact_mod_cast hpx.trans hx₂
        simpa using le_antisymm hp₂ hp.two_le
      exact (weight_mono hsingleton).trans (by norm_num [weight])
  have hadd : weight (clip Q x \ clip Q (Real.sqrt x)) + weight (clip Q (Real.sqrt x)) =
      weight (clip Q x) := sum_sdiff hsub
  linarith [(weight_mono hd).trans hb]

-- Clipping the set of large primes at the two endpoints sandwiches a partial block.
private lemma clip_productSet_energy {B Q : Finset ℕ} {x E U : ℝ} (hx₁ : 1 < Real.sqrt x)
    (hBpos : ∀ b ∈ B, 0 < b) (hBbound : ∀ b ∈ B, (b : ℝ) ≤ Real.sqrt x)
    (hcQ : ∀ b ∈ B, ∀ p ∈ Q, b.Coprime p) (hQ : ∀ p ∈ Q, p.Prime)
    (hE : 1 ≤ E) (hBE' : energy B B ≤ E * weight B ^ 2) (hBu' : weight B ≤ E * U) :
    Real.sqrt (energy (clip (productSet B Q) x) (clip (productSet B Q) x)) ≤
      E * (weight (clip (productSet B Q) x) + 17 * E * U) := by
  let Q₁ := clip Q x
  let Q₂ := clip Q (Real.sqrt x)
  have hc₁ : ∀ b ∈ B, ∀ p ∈ Q₁, b.Coprime p :=
    fun b hb p hp => hcQ b hb p (clip_subset _ _ hp)
  have hc₂ : ∀ b ∈ B, ∀ p ∈ Q₂, b.Coprime p :=
    fun b hb p hp => hcQ b hb p (clip_subset _ _ hp)
  have hlo : productSet B Q₂ ⊆ clip (productSet B Q) x := by
    intro n hn
    obtain ⟨⟨b, p⟩, hbp, rfl⟩ := mem_image.mp hn
    obtain ⟨hb, hp⟩ := mem_product.mp hbp
    obtain ⟨hpQ, hpx⟩ := mem_clip.mp hp
    refine mem_clip.mpr ⟨mem_image.mpr ⟨(b, p), mem_product.mpr ⟨hb, hpQ⟩, rfl⟩, ?_⟩
    rw [Nat.cast_mul]
    exact (mul_le_mul (hBbound b hb) hpx
      (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (Real.sqrt_pos.mp (zero_lt_one.trans hx₁)).le)
  have hhi : clip (productSet B Q) x ⊆ productSet B Q₁ := by
    intro n hn
    obtain ⟨hn, hnx⟩ := mem_clip.mp hn
    obtain ⟨⟨b, p⟩, hbp, rfl⟩ := mem_image.mp hn
    obtain ⟨hb, hp⟩ := mem_product.mp hbp
    have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hBpos b hb
    rw [Nat.cast_mul] at hnx
    exact mem_image.mpr ⟨(b, p), mem_product.mpr ⟨hb, mem_clip.mpr
      ⟨hp, (le_mul_of_one_le_left (Nat.cast_nonneg _) hb₁).trans hnx⟩⟩, rfl⟩
  have hclip := weight_clip_prime_le hx₁ hQ
  change weight Q₁ ≤ weight Q₂ + 16 at hclip
  have hlow := weight_mono hlo
  rw [weight_productSet hBpos hc₂] at hlow
  have hprime := prime_energy (s := Q₁) (fun p hp => hQ p (clip_subset _ _ hp))
  have hclipE := (energy_mono hhi hhi).trans_eq (energy_productSet hBpos hc₁)
  have hE₀ : 0 ≤ E := zero_le_one.trans hE
  have hB₀ := weight_nonneg B
  have hQ₀ := weight_nonneg Q₁
  have htop : Real.sqrt (energy (clip (productSet B Q) x) (clip (productSet B Q) x)) ≤
      E * (weight B * (weight Q₁ + 1)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg hE₀ (mul_nonneg hB₀ (by linarith only [hQ₀])), hclipE.trans ?_⟩
    have h₁ : energy Q₁ Q₁ ≤ (weight Q₁ + 1) ^ 2 := by
      exact hprime.trans (by nlinarith only [hQ₀])
    have he : E ≤ E ^ 2 := by
      simpa only [mul_one, ← sq] using mul_le_mul_of_nonneg_left hE hE₀
    have h₂ : energy B B ≤ E ^ 2 * weight B ^ 2 :=
      hBE'.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    calc
      _ ≤ (E ^ 2 * weight B ^ 2) * (weight Q₁ + 1) ^ 2 :=
        mul_le_mul h₂ h₁ (energy_nonneg _ _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := by ring
  apply htop.trans
  apply mul_le_mul_of_nonneg_left _ hE₀
  have haux := mul_le_mul_of_nonneg_left hclip hB₀
  have hlarge := mul_le_mul_of_nonneg_left hBu' (by norm_num : (0 : ℝ) ≤ 17)
  linarith only [haux, hlow, hlarge]

private noncomputable def stageTime (C : ℝ) (k : ℕ) : ℝ := ((k : ℝ) / C) ^ 2

private noncomputable def stageCutoff (C : ℝ) (k : ℕ) : ℝ := cutoff (stageTime C k)

private lemma stageCutoff_strictMono {C : ℝ} (hC : 0 < C) : StrictMono (stageCutoff C) := by
  intro i j hij
  apply cutoff_mono
  unfold stageTime
  have hi : 0 ≤ (i : ℝ) / C := div_nonneg (Nat.cast_nonneg _) hC.le
  have hj : 0 < (j : ℝ) / C := div_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hij)) hC
  exact sq_lt_sq' ((neg_lt_zero.mpr hj).trans_le hi)
    (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hC)

private lemma exists_block {C : ℝ} (hC : 0 < C) :
    let a := 1 / (32 * C ^ 2)
    let E := Real.exp (1 / a)
    ∀ᶠ k : ℕ in atTop, ∃ F : Finset ℕ,
      (∀ n ∈ F, stageCutoff C k < (n : ℝ) ∧ (n : ℝ) ≤ stageCutoff C (k + 1)) ∧
      fullWeight a k ≤ weight F ∧ weight F ≤ 2 * E * fullWeight a k ∧
      ∀ x : ℝ, stageCutoff C k ≤ x →
        Real.sqrt (energy (clip F x) (clip F x)) ≤
          E * (weight (clip F x) + 17 * E * smallWeight a k) := by
  classical
  intro a E
  have ha : 0 < a := by dsimp [a]; positivity
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  obtain ⟨T, hT⟩ := weight_primesBetween_lower
  let c : ℝ := 1 / C ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have ha_eq : a = c / 32 := by unfold a c; ring
  have hcast : ∀ᶠ k : ℕ in atTop, max 1 (max (2 / a)
      (max (64 / c) (max (|T| + 1) ((|T| + |Real.log 2| + 1) * (16 / c)))))
      ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hcast] with k hk
  simp only [max_le_iff] at hk
  obtain ⟨hk₁, hka, hkc, hkT, hkD⟩ := hk
  have hk' : 0 < (k : ℝ) := by linarith
  have hak : 2 ≤ a * k := by
    have := (div_le_iff₀ ha).mp hka
    linarith
  let t := stageTime C k
  let v := stageTime C (k + 1) - Real.log 2
  have ht : t = c * (k : ℝ) ^ 2 := by dsimp [t, stageTime, c]; ring
  have hv : v = t + c * (2 * k + 1) - Real.log 2 := by
    dsimp [v, t, stageTime, c]
    push_cast
    ring
  have hck : 64 ≤ c * k := by
    have := (div_le_iff₀ hc).mp hkc
    linarith
  have hbound : 16 * (|T| + |Real.log 2| + 1) ≤ c * k := by
    rw [mul_comm c]
    have he : 16 * (|T| + |Real.log 2| + 1) / c =
        (|T| + |Real.log 2| + 1) * (16 / c) := by ring
    exact (div_le_iff₀ hc).mp (he.symm ▸ hkD)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have htv : t ≤ v := by
    rw [hv]
    nlinarith [le_abs_self (Real.log 2), abs_nonneg T]
  have hTt : T ≤ t := by
    rw [ht]
    nlinarith [le_abs_self T,
      mul_le_mul_of_nonneg_right hck (Nat.cast_nonneg (α := ℝ) k)]
  let P := primesBetween (cutoff T) (cutoff (t / 2))
  have hTt' : T ≤ t / 2 := by
    rw [ht]
    nlinarith [le_abs_self T,
      mul_le_mul_of_nonneg_right hck (Nat.cast_nonneg (α := ℝ) k)]
  have hP (p : ℕ) (hp : p ∈ P) := (mem_primesBetween (cutoff_pos _).le (cutoff_pos _).le).mp hp
  have hcap : (k : ℝ) * (a * k + 1) ≤ weight P := by
    have h := hT T (t / 2) le_rfl hTt'
    change _ - 1 / 4 ≤ weight P at h
    rw [ht] at h
    rw [ha_eq]
    nlinarith [le_abs_self T,
      mul_le_mul_of_nonneg_right hck (Nat.cast_nonneg (α := ℝ) k)]
  obtain ⟨B, hB, hBsize, hBl, hBu, hBE⟩ :=
    exists_prime_product P (fun p hp => (hP p hp).1) k (a * k) (by positivity) hcap
  have hBpos (n : ℕ) (hn : n ∈ B) := (hB n hn).1
  have hBbound (n : ℕ) (hn : n ∈ B) : (n : ℝ) ≤ Real.sqrt (cutoff t) := by
    apply (hBsize (cutoff (t / 2)) (cutoff_one_lt _).le (fun p hp => (hP p hp).2.2) n hn).trans
    apply pow_cutoff_le_sqrt
    apply le_trans _ (Real.add_one_le_exp (t / 2))
    rw [ht]
    nlinarith [mul_le_mul_of_nonneg_right hck (Nat.cast_nonneg (α := ℝ) k)]
  have hrat : (k : ℝ) / (a * k) = 1 / a := by field_simp
  have hBu' : weight B ≤ E * smallWeight a k := by
    exact hBu.trans (by simpa only [hrat, E, smallWeight] using pow_add_one_le (mul_pos ha hk') k)
  have hBE' : energy B B ≤ E * weight B ^ 2 :=
    hBE.trans (mul_le_mul_of_nonneg_right
      (by simpa only [hrat] using energy_factor_le (mul_pos ha hk') k) (sq_nonneg _))
  let Q₀ := primesBetween (cutoff t) (cutoff v)
  have hQcap : a * k ≤ weight Q₀ := by
    have h := hT t v hTt htv
    change _ - 1 / 4 ≤ weight Q₀ at h
    rw [hv] at h
    rw [ha_eq]
    nlinarith [le_abs_self (Real.log 2), abs_nonneg T]
  obtain ⟨Q, hQQ, hQl, hQu⟩ := exists_weight_subset Q₀ (by positivity) hQcap
  have hQ (p : ℕ) (hp : p ∈ Q) :=
    (mem_primesBetween (cutoff_pos _).le (cutoff_pos _).le).mp (hQQ hp)
  have hcQ : ∀ b ∈ B, ∀ p ∈ Q, b.Coprime p := by
    intro b hb p hp
    apply Nat.Coprime.symm
    refine ((hQ p hp).1.coprime_iff_not_dvd).mpr fun hd => ?_
    have hp' := hP p ((hB b hb).2 p (hQ p hp).1 hd)
    have ht₀ : t / 2 ≤ t := by
      have ht₀' : 0 ≤ t := by dsimp [t, stageTime]; positivity
      linarith
    exact (hQ p hp).2.1.not_ge (hp'.2.2.trans (cutoff_mono.monotone ht₀))
  have hfull := weight_productSet hBpos hcQ
  refine ⟨productSet B Q, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨⟨b, p⟩, hbq, rfl⟩ := mem_image.mp hn
    obtain ⟨hb, hp⟩ := mem_product.mp hbq
    have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hBpos b hb
    have hp' := hQ p hp
    rw [Nat.cast_mul]
    refine ⟨hp'.2.1.trans_le (le_mul_of_one_le_left (Nat.cast_nonneg _) hb₁), ?_⟩
    have hp₂ : (p : ℝ) ≤ Real.sqrt (stageCutoff C (k + 1)) := by
      rw [stageCutoff, sqrt_cutoff]
      exact hp'.2.2
    have hb₂ := (hBbound b hb).trans (Real.sqrt_le_sqrt
      ((stageCutoff_strictMono hC).monotone (Nat.le_succ _)))
    exact (mul_le_mul hb₂ hp₂ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (cutoff_pos _).le)
  · rw [hfull]
    exact mul_le_mul hBl hQl (by positivity) (weight_nonneg _)
  · rw [hfull]
    have hq : weight Q ≤ 2 * (a * k) := by linarith
    calc
      _ ≤ (E * smallWeight a k) * (2 * (a * k)) :=
        mul_le_mul hBu' hq (weight_nonneg _) (by dsimp [smallWeight]; positivity)
      _ = _ := by unfold fullWeight; ring
  · intro x hx
    have hx₁ : 1 < Real.sqrt x := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) ((cutoff_one_lt _).trans_le hx)
    exact clip_productSet_energy hx₁ hBpos
      (fun b hb => (hBbound b hb).trans (Real.sqrt_le_sqrt hx)) hcQ
      (fun p hp => (hQ p hp).1) hE hBE' hBu'

private lemma fullWeight_sum {a : ℝ} (ha : 0 < a) {N k : ℕ} (hN : 2 ≤ a * N) (hk : N ≤ k) :
    ∑ i ∈ Icc N k, fullWeight a i ≤ 2 * fullWeight a k := by
  have hn (i : ℕ) : 0 ≤ fullWeight a i := by unfold fullWeight smallWeight; positivity
  induction k, hk using Nat.le_induction with
  | base =>
    simp
    linarith [hn N]
  | succ k hk ih =>
    have he : Icc N (k + 1) = insert (k + 1) (Icc N k) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, sum_insert (by simp)]
    have hka : 2 ≤ a * k := hN.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) ha.le)
    linarith [fullWeight_step ha k hka]

private lemma mem_naturals_real {A : Set ℕ} {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    n ∈ naturalsInSetUpTo A x ↔ 0 < n ∧ (n : ℝ) ≤ x ∧ n ∈ A := by
  classical
  simp [naturalsInSetUpTo, Nat.le_floor_iff hx, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero,
    and_assoc]

private lemma assemble_blocks {C a E : ℝ} (hC : 0 < C) (ha : 0 < a) (hE : 1 ≤ E)
    {F : ℕ → Finset ℕ} {N : ℕ} (hN : 2 ≤ a * N)
    (hF : ∀ k ≥ N,
      (∀ n ∈ F k, stageCutoff C k < (n : ℝ) ∧ (n : ℝ) ≤ stageCutoff C (k + 1)) ∧
      fullWeight a k ≤ weight (F k) ∧ weight (F k) ≤ 2 * E * fullWeight a k ∧
      ∀ x : ℝ, stageCutoff C k ≤ x →
        Real.sqrt (energy (clip (F k) x) (clip (F k) x)) ≤
          E * (weight (clip (F k) x) + 17 * E * smallWeight a k)) :
    ∃ (A : Set ℕ) (K : ℝ), 0 < K ∧
      ∀ k : ℕ, N < k → ∀ x : ℝ, stageCutoff C k ≤ x → x < stageCutoff C (k + 1) →
        fullWeight a (k - 1) ≤ recipSumUpTo A x ∧
        recipSumUpTo A x ≤ 4 * E * fullWeight a k ∧
        lcmReciprocalSum A x ≤ K * recipSumUpTo A x ^ 2 := by
  classical
  let A : Set ℕ := {n | ∃ i ≥ N, n ∈ F i}
  let D := 2 * Real.exp 1
  let H := 38 * E ^ 2 + E * (1 + 17 * E * D)
  have hH : 0 < H := by dsimp [H, D]; positivity
  refine ⟨A, H ^ 2, sq_pos_of_pos hH, ?_⟩
  intro k hk x hx hx'
  let B (i : ℕ) := clip (F i) x
  let S := (Icc N k).biUnion B
  have hpos (i : ℕ) (hi : N ≤ i) (n : ℕ) (hn : n ∈ F i) : 0 < n :=
    Nat.cast_pos.mp ((cutoff_pos _).trans ((hF i hi).1 n hn).1)
  have hS : naturalsInSetUpTo A x = S := by
    ext n
    rw [mem_naturals_real ((cutoff_pos _).le.trans hx), mem_biUnion]
    constructor
    · rintro ⟨_, hnx, i, hi, hn⟩
      have hik : i ≤ k := by
        by_contra! he
        exact hx'.not_ge (((stageCutoff_strictMono hC).monotone (by omega)).trans
          (((hF i hi).1 n hn).1.le.trans hnx))
      exact ⟨i, mem_Icc.mpr ⟨hi, hik⟩, mem_clip.mpr ⟨hn, hnx⟩⟩
    · rintro ⟨i, hi, hn⟩
      obtain ⟨hnF, hnx⟩ := mem_clip.mp hn
      have hNi := (mem_Icc.mp hi).1
      exact ⟨hpos i hNi n hnF, hnx, i, hNi, hnF⟩
  have hm : N ≤ k - 1 := by omega
  have hprev : F (k - 1) ⊆ S := by
    intro n hn
    refine mem_biUnion.mpr ⟨k - 1, mem_Icc.mpr ⟨hm, by omega⟩, mem_clip.mpr ⟨hn, ?_⟩⟩
    have h := ((hF (k - 1) hm).1 n hn).2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    exact h.trans hx
  have hlow : fullWeight a (k - 1) ≤ weight S := (hF _ hm).2.1.trans (weight_mono hprev)
  have hw (i : ℕ) (hi : N ≤ i) : weight (B i) ≤ 2 * E * fullWeight a i :=
    (weight_mono (clip_subset _ _)).trans (hF i hi).2.2.1
  have hupper : weight S ≤ 4 * E * fullWeight a k := calc
    _ ≤ ∑ i ∈ Icc N k, weight (B i) := weight_biUnion_le
    _ ≤ ∑ i ∈ Icc N k, 2 * E * fullWeight a i :=
      sum_le_sum fun i hi => hw i (mem_Icc.mp hi).1
    _ ≤ _ := by
      rw [← mul_sum]
      convert mul_le_mul_of_nonneg_left (fullWeight_sum ha hN hk.le) (by positivity : 0 ≤ 2 * E)
        using 1
      ring
  have hL : lcmReciprocalSum A x = energy S S := by
    simp only [lcmReciprocalSum, hS, energy, one_div]
  have hW : recipSumUpTo A x = weight S := by simp only [recipSumUpTo, hS, weight, one_div]
  rw [hL, hW]
  refine ⟨hlow, hupper, ?_⟩
  have hnorm := energy_biUnion_le (I := Icc N k) (B := B)
    fun i hi n hn => hpos i (mem_Icc.mp hi).1 n (mem_clip.mp hn).1
  refine hnorm.trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) _ _
  have hc : ∀ i ∈ Icc N (k - 1),
      Real.sqrt (energy (B i) (B i)) ≤ 19 * E ^ 2 * fullWeight a i := by
    intro i hi
    obtain ⟨hNi, hik⟩ := mem_Icc.mp hi
    have hxi : stageCutoff C i ≤ x :=
      ((stageCutoff_strictMono hC).monotone (by omega : i ≤ k)).trans hx
    have hsmall : smallWeight a i ≤ fullWeight a i := by
      unfold fullWeight
      apply le_mul_of_one_le_right (by unfold smallWeight; positivity)
      exact (by norm_num : (1 : ℝ) ≤ 2).trans
        (hN.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hNi) ha.le))
    have h := (hF i hNi).2.2.2 x hxi
    change Real.sqrt (energy (B i) (B i)) ≤ E * (weight (B i) + 17 * E * smallWeight a i) at h
    apply h.trans
    calc
      _ ≤ E * (2 * E * fullWeight a i + 17 * E * fullWeight a i) :=
        mul_le_mul_of_nonneg_left (add_le_add (hw i hNi)
          (mul_le_mul_of_nonneg_left hsmall (by positivity))) (by positivity)
      _ = _ := by ring
  have hsum : ∑ i ∈ Icc N (k - 1), Real.sqrt (energy (B i) (B i)) ≤ 38 * E ^ 2 * weight S := calc
    _ ≤ ∑ i ∈ Icc N (k - 1), 19 * E ^ 2 * fullWeight a i := sum_le_sum hc
    _ ≤ 19 * E ^ 2 * (2 * fullWeight a (k - 1)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (fullWeight_sum ha hN hm) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      norm_num [show 19 * E ^ 2 * 2 = 38 * E ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left hlow (by positivity)
  have hactiveW : weight (B k) ≤ weight S :=
    weight_mono fun n hn => mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk.le, le_rfl⟩, hn⟩
  have hactiveU : smallWeight a k ≤ D * weight S := by
    have h := smallWeight_succ ha (k := k - 1) (by
      have hN₀ : 0 < N := by
        by_contra! h
        have : N = 0 := by omega
        norm_num [this] at hN
      omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    exact h.trans (mul_le_mul_of_nonneg_left hlow (by positivity))
  have hactive : Real.sqrt (energy (B k) (B k)) ≤ E * (1 + 17 * E * D) * weight S := by
    refine ((hF k hk.le).2.2.2 x hx).trans ?_
    calc
      _ ≤ E * (weight S + 17 * E * (D * weight S)) :=
        mul_le_mul_of_nonneg_left (add_le_add hactiveW
          (mul_le_mul_of_nonneg_left hactiveU (by positivity))) (by positivity)
      _ = _ := by ring
  have hind : Icc N k = insert k (Icc N (k - 1)) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [hind, sum_insert (by simp [mem_Icc]; omega)]
  calc
    _ ≤ E * (1 + 17 * E * D) * weight S + 38 * E ^ 2 * weight S := add_le_add hactive hsum
    _ = _ := by dsimp [H]; ring

private lemma tendsto_truncLog : Tendsto truncLog atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_left _ _) Real.tendsto_log_atTop

private lemma tendsto_truncLog2 : Tendsto truncLog2 atTop atTop :=
  tendsto_truncLog.comp tendsto_truncLog

private lemma tendsto_truncLog3 : Tendsto truncLog3 atTop atTop :=
  tendsto_truncLog.comp tendsto_truncLog2

private lemma eventually_truncLog3_eq :
    ∀ᶠ x : ℝ in atTop, truncLog3 x = Real.log (truncLog2 x) := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_truncLog2).eventually
    (eventually_ge_atTop 1)] with x hx
  exact max_eq_left hx

private lemma eventually_cutoff_truncLog2 :
    ∀ᶠ x : ℝ in atTop, cutoff (truncLog2 x) = x := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop 1)] with x hx hx₁ hx₂
  have hinner : truncLog x = Real.log x := max_eq_left hx₁
  have houter : truncLog2 x = Real.log (Real.log x) := by
    unfold truncLog2 truncLog
    change max (Real.log (truncLog x)) 1 = _
    rw [hinner]
    exact max_eq_left hx₂
  rw [houter, cutoff, Real.exp_log (zero_lt_one.trans_le hx₁), Real.exp_log hx]

private noncomputable def index (C : ℝ) (x : ℝ) : ℕ :=
  ⌊C * Real.sqrt (truncLog2 x)⌋₊

private lemma tendsto_indexArg {C : ℝ} (hC : 0 < C) :
    Tendsto (fun x => C * Real.sqrt (truncLog2 x)) atTop atTop :=
  (tendsto_const_mul_atTop_of_pos hC).mpr (Real.tendsto_sqrt_atTop.comp tendsto_truncLog2)

private lemma tendsto_index {C : ℝ} (hC : 0 < C) : Tendsto (index C) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_indexArg hC)

private lemma eventually_stage {C : ℝ} (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, stageCutoff C (index C x) ≤ x ∧
      x < stageCutoff C (index C x + 1) := by
  filter_upwards [eventually_cutoff_truncLog2] with x hx
  let t := truncLog2 x
  let u := Real.sqrt t
  let k := index C x
  have harg : 0 ≤ C * u := by positivity
  have hlow : (k : ℝ) / C ≤ u := (div_le_iff₀ hC).mpr (by
    rw [mul_comm]
    exact Nat.floor_le harg)
  have hupper : u < ((k + 1 : ℕ) : ℝ) / C := (lt_div_iff₀ hC).mpr (by
    rw [mul_comm, Nat.cast_succ]
    exact Nat.lt_floor_add_one _)
  have hsq : u ^ 2 = t := Real.sq_sqrt (zero_le_one.trans (one_le_truncLog _))
  have hu : 0 ≤ u := Real.sqrt_nonneg t
  have hl : ((k : ℝ) / C) ^ 2 ≤ t := by
    rw [← hsq]
    exact sq_le_sq' ((neg_nonpos.mpr hu).trans (div_nonneg (Nat.cast_nonneg _) hC.le)) hlow
  have hh : t < (((k + 1 : ℕ) : ℝ) / C) ^ 2 := by
    rw [← hsq]
    exact sq_lt_sq' ((neg_lt_zero.mpr
      (div_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hC)).trans_le hu) hupper
  exact ⟨(cutoff_mono.monotone hl).trans_eq hx, hx.symm.trans_lt (cutoff_mono hh)⟩

private noncomputable def growthScale (x : ℝ) : ℝ :=
  Real.sqrt (truncLog2 x) * truncLog3 x

private lemma growthScale_pos (x : ℝ) : 0 < growthScale x := by
  exact mul_pos (Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_truncLog _)))
    (zero_lt_one.trans_le (one_le_truncLog _))

private lemma tendsto_growthScale : Tendsto growthScale atTop atTop :=
  tendsto_atTop_mono (fun x => le_mul_of_one_le_right (Real.sqrt_nonneg (truncLog2 x))
    (one_le_truncLog (truncLog2 x))) (Real.tendsto_sqrt_atTop.comp tendsto_truncLog2)

private lemma fullWeight_pos {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 0 < k) :
    0 < fullWeight a k := by
  unfold fullWeight smallWeight
  positivity

private lemma tendsto_log_fullWeight {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (j : ℝ → ℕ) (hj : ∀ᶠ x in atTop, 0 < j x)
    (hjr : Tendsto (fun x => (j x : ℝ) / (C * Real.sqrt (truncLog2 x))) atTop (𝓝 1)) :
    Tendsto (fun x => Real.log (fullWeight a (j x)) / growthScale x) atTop (𝓝 (C / 2)) := by
  let u (x : ℝ) := Real.sqrt (truncLog2 x)
  have hu (x : ℝ) : 0 < u x := Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_truncLog _))
  have ht : Tendsto u atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_truncLog2
  have hvanish : Tendsto (fun x => (1 : ℝ) / u x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hfirst : Tendsto (fun x => ((j x : ℝ) + 1) / u x) atTop (𝓝 C) := by
    refine (by simpa using (hjr.const_mul C).add hvanish :
      Tendsto (fun x => C * ((j x : ℝ) / (C * u x)) + 1 / u x) atTop (𝓝 C)).congr ?_
    intro x
    field_simp [(hu x).ne', hC.ne']
  have hlog := hjr.log (one_ne_zero : (1 : ℝ) ≠ 0)
  have hnear := (hlog.const_add (Real.log (a * C))).div_atTop tendsto_truncLog3
  have hsecond : Tendsto (fun x => Real.log (a * j x) / truncLog3 x) atTop (𝓝 (1 / 2)) := by
    refine (by simpa only [zero_add] using hnear.add_const (1 / 2 : ℝ) :
      Tendsto (fun x => (Real.log (a * C) + Real.log ((j x : ℝ) / (C * u x))) /
        truncLog3 x + 1 / 2) atTop (𝓝 (1 / 2))).congr' ?_
    filter_upwards [hj, eventually_truncLog3_eq] with x hj₀ h₃
    have hju : 0 < (j x : ℝ) / (C * u x) :=
      div_pos (Nat.cast_pos.mpr hj₀) (mul_pos hC (hu x))
    have he : a * (j x : ℝ) = (a * C) * ((j x : ℝ) / (C * u x)) * u x := by
      field_simp [(hu x).ne', hC.ne']
    have hlogu : Real.log (u x) = truncLog3 x / 2 := by
      change Real.log (Real.sqrt (truncLog2 x)) = _
      have ht₀ : 0 < truncLog2 x := zero_lt_one.trans_le (one_le_truncLog _)
      rw [Real.sqrt_eq_rpow, Real.log_rpow ht₀, h₃]
      ring
    have h₃₀ : truncLog3 x ≠ 0 := (zero_lt_one.trans_le (one_le_truncLog _)).ne'
    rw [he, Real.log_mul (mul_pos (mul_pos ha hC) hju).ne' (hu x).ne',
      Real.log_mul (mul_pos ha hC).ne' hju.ne', hlogu]
    field_simp
  have hmul := hfirst.mul hsecond
  refine (by simpa only [div_eq_mul_inv, one_mul] using hmul :
    Tendsto (fun x => (((j x : ℝ) + 1) / u x) *
      (Real.log (a * j x) / truncLog3 x)) atTop (𝓝 (C / 2))).congr' ?_
  filter_upwards [hj] with x hx
  have hn : 0 < a * (j x : ℝ) := mul_pos ha (Nat.cast_pos.mpr hx)
  unfold fullWeight smallWeight growthScale
  rw [Real.log_mul (pow_pos hn _).ne' hn.ne', Real.log_pow]
  dsimp [u]
  ring

private lemma asymptotic_from_bounds {A : Set ℕ} {C a U : ℝ}
    (hC : 0 < C) (ha : 0 < a) (hU : 0 < U)
    (hb : ∀ᶠ x : ℝ in atTop, fullWeight a (index C x - 1) ≤ recipSumUpTo A x ∧
      recipSumUpTo A x ≤ U * fullWeight a (index C x)) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ x in atTop, recipSumUpTo A x = Real.exp
        ((C / 2 + e x) * truncLog2 x ^ (1 / 2 : ℝ) * truncLog3 x) := by
  let r (x : ℝ) := C * Real.sqrt (truncLog2 x)
  let k := index C
  have hr := tendsto_indexArg hC
  have hk := tendsto_index hC
  have hk₂ : ∀ᶠ x : ℝ in atTop, 2 ≤ k x := hk.eventually (eventually_ge_atTop 2)
  have hratio : Tendsto (fun x => (k x : ℝ) / r x) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hr
  have hvanish : Tendsto (fun x => (1 : ℝ) / r x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hr
  have hratio' : Tendsto (fun x => ((k x - 1 : ℕ) : ℝ) / r x) atTop (𝓝 1) := by
    refine (by simpa only [sub_zero] using hratio.sub hvanish :
      Tendsto (fun x => (k x : ℝ) / r x - 1 / r x) atTop (𝓝 1)).congr' ?_
    filter_upwards [hk₂] with x hx
    rw [Nat.cast_sub (by omega : 1 ≤ k x), Nat.cast_one, sub_div]
  have hlo := tendsto_log_fullWeight ha hC (fun x => k x - 1)
    (hk₂.mono fun _ hx => by omega) hratio'
  have hup := tendsto_log_fullWeight ha hC k (hk₂.mono fun _ hx => by omega) hratio
  have hconst : Tendsto (fun x => Real.log U / growthScale x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_growthScale
  have hup' : Tendsto (fun x => Real.log (U * fullWeight a (k x)) / growthScale x)
      atTop (𝓝 (C / 2)) := by
    refine (by simpa only [zero_add] using hconst.add hup :
      Tendsto (fun x => Real.log U / growthScale x +
        Real.log (fullWeight a (k x)) / growthScale x) atTop (𝓝 (C / 2))).congr' ?_
    filter_upwards [hk₂] with x hx
    rw [Real.log_mul hU.ne' (fullWeight_pos ha (by omega : 0 < k x)).ne', add_div]
  have hpos : ∀ᶠ x in atTop, 0 < recipSumUpTo A x := by
    filter_upwards [hk₂, hb] with x hx hb
    exact (fullWeight_pos ha (by omega : 0 < k x - 1)).trans_le hb.1
  let f (x : ℝ) := Real.log (recipSumUpTo A x) / growthScale x
  have hf : Tendsto f atTop (𝓝 (C / 2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup'
    · filter_upwards [hk₂, hb] with x hx hb
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (fullWeight_pos ha (by omega : 0 < k x - 1)) hb.1)
        (growthScale_pos x).le
    · filter_upwards [hpos, hb] with x hx hb
      exact div_le_div_of_nonneg_right (Real.log_le_log hx hb.2) (growthScale_pos x).le
  refine ⟨fun x => f x - C / 2, by simpa only [sub_self] using hf.sub_const (C / 2), ?_⟩
  filter_upwards [hpos] with x hx
  rw [← Real.sqrt_eq_rpow]
  have he : (C / 2 + (f x - C / 2)) * Real.sqrt (truncLog2 x) * truncLog3 x =
      Real.log (recipSumUpTo A x) := by
    have hc : C / 2 + (f x - C / 2) = f x := by ring
    rw [hc, mul_assoc]
    exact div_mul_cancel₀ _ (growthScale_pos x).ne'
  rw [he, Real.exp_log hx]

end Helpers

/-- **Dense sets with unusually large least common multiples.** Let $\operatorname{Log}_2$ and
$\operatorname{Log}_3$ be the second and third iterated truncated logarithms. For a set $A$ of
natural numbers and real $x$, write $S_A(x) = \sum_{n \in A,\ 1 \le n \le x} 1/n$, and write
$L_A(x)$ for the sum of $1/\operatorname{lcm}(n, m)$ over all ordered pairs $(n, m)$ with
$n, m \in A$, $1 \le n \le x$ and $1 \le m \le x$. Then for every real $C_0 > 0$ there is a set
$A$ of natural numbers with the following two properties. First, there is a function
$\varepsilon : \mathbb{R} \to \mathbb{R}$ with $\varepsilon(x) \to 0$ as $x \to \infty$ such that
for all sufficiently large real $x$,
$S_A(x) = \exp((C_0/2 + \varepsilon(x))(\operatorname{Log}_2 x)^{1/2} \operatorname{Log}_3 x)$.
Second, there is a constant $K > 0$ such that $L_A(x) \le K\, S_A(x)^2$ for all sufficiently
large real $x$.

The source presents this as a negative answer to Erdős problem #442. Its accompanying claim that
the exponent is optimal is made precise by Theorem 2(ii) and is stated separately.

Source: Terence Tao, *Dense Sets of Natural Numbers with Unusually Large Least Common Multiples*,
INTEGERS 24 (2024), Article A100, Theorem 1.
-/
public theorem exists_dense_set_large_lcm :
    ∀ C₀ : ℝ, 0 < C₀ →
      ∃ A : Set ℕ,
        (∃ e : ℝ → ℝ,
          Tendsto e atTop (nhds 0) ∧
          ∀ᶠ x in atTop,
            recipSumUpTo A x =
              Real.exp ((C₀ / 2 + e x) *
                truncLog2 x ^ (1 / 2 : ℝ) * truncLog3 x)) ∧
        ∃ K : ℝ, 0 < K ∧
          ∀ᶠ x in atTop,
            lcmReciprocalSum A x ≤ K * recipSumUpTo A x ^ 2
    := by
  intro C₀ hC₀
  classical
  let a := 1 / (32 * C₀ ^ 2)
  let E := Real.exp (1 / a)
  have ha : 0 < a := by dsimp [a]; positivity
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hbig : ∀ᶠ k : ℕ in atTop, 2 ≤ a * k :=
    ((tendsto_const_mul_atTop_of_pos ha).mpr tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hbig.and (exists_block hC₀))
  let F (k : ℕ) : Finset ℕ := if hk : N ≤ k then Classical.choose ((hN k hk).2) else ∅
  have hF (k : ℕ) (hk : N ≤ k) :
      (∀ n ∈ F k, stageCutoff C₀ k < (n : ℝ) ∧ (n : ℝ) ≤ stageCutoff C₀ (k + 1)) ∧
      fullWeight a k ≤ weight (F k) ∧ weight (F k) ≤ 2 * E * fullWeight a k ∧
      ∀ x : ℝ, stageCutoff C₀ k ≤ x →
        Real.sqrt (energy (clip (F k) x) (clip (F k) x)) ≤
          E * (weight (clip (F k) x) + 17 * E * smallWeight a k) := by
    simpa only [F, dite_eq_left hk] using Classical.choose_spec ((hN k hk).2)
  obtain ⟨A, K, hK, hA⟩ := assemble_blocks hC₀ ha hE (hN N le_rfl).1 hF
  have hfinal : ∀ᶠ x : ℝ in atTop,
      fullWeight a (index C₀ x - 1) ≤ recipSumUpTo A x ∧
      recipSumUpTo A x ≤ 4 * E * fullWeight a (index C₀ x) ∧
      lcmReciprocalSum A x ≤ K * recipSumUpTo A x ^ 2 := by
    filter_upwards [(tendsto_index hC₀).eventually (eventually_gt_atTop N),
      eventually_stage hC₀] with x hNx hx
    exact hA _ hNx x hx.1 hx.2
  exact ⟨A, asymptotic_from_bounds hC₀ ha (by positivity)
    (hfinal.mono fun _ h => ⟨h.1, h.2.1⟩), K, hK, hfinal.mono fun _ h => h.2.2⟩

end

end MetaMathlibExt
