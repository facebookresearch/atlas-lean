/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.InformationTheory.Pinsker

@[expose] public section

/-! # Le Cam's bound in KL form

For two distributions on a finite type, any test's error
probabilities sum to at least `1 - √(KL / 2)`: Le Cam's two-point
bound composed with Pinsker's inequality. This is the KL
corollary of roadmap package ML-44 of the Atlas TCS canon
roadmap. The KL divergence is Mathlib's `InformationTheory.klDiv`.

Source: Tsybakov, Introduction to Nonparametric Estimation
(2009), Section 2.2.
-/

open Finset

private theorem pmf_toReal_sum_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a, (p a).toReal = 1 := by
  have hsum : ∑ a, p a = (1 : ENNReal) := by
    have h := PMF.tsum_coe p
    rwa [tsum_fintype] at h
  have hfin : ∀ a ∈ Finset.univ, p a ≠ ⊤ := fun a _ => PMF.apply_ne_top p a
  calc ∑ a, (p a).toReal = (∑ a, p a).toReal := (ENNReal.toReal_sum hfin).symm
    _ = (1 : ENNReal).toReal := by rw [hsum]
    _ = 1 := ENNReal.toReal_one

private theorem pmf_toReal_support {α : Type*} [Fintype α] (p q : PMF α)
    (hsupp : ∀ a, (q a) = 0 → (p a) = 0) (a : α)
    (h : (q a).toReal = 0) : (p a).toReal = 0 := by
  rw [ENNReal.toReal_eq_zero_iff] at h ⊢
  rcases h with h | h
  · exact Or.inl (hsupp a h)
  · exact absurd h (PMF.apply_ne_top q a)

/-- If `v` is nonnegative on `s` and `u` vanishes wherever `v` does on `s`, then
`∑ a ∈ s, v a = 0` implies `∑ a ∈ s, u a = 0`. -/
private theorem sum_eq_zero_of_support {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hv : ∀ a ∈ s, 0 ≤ v a) (hsupp : ∀ a ∈ s, v a = 0 → u a = 0) :
    ∑ a ∈ s, v a = 0 → ∑ a ∈ s, u a = 0 := by
  intro hV0
  apply Finset.sum_eq_zero
  intro a ha
  exact hsupp a ha ((Finset.sum_eq_zero_iff_of_nonneg hv).mp hV0 a ha)

private theorem log_sum_ineq {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ a ∈ s, 0 ≤ u a) (hv : ∀ a ∈ s, 0 ≤ v a)
    (hsupp : ∀ a ∈ s, v a = 0 → u a = 0) :
    (∑ a ∈ s, u a) * Real.log ((∑ a ∈ s, u a) / (∑ a ∈ s, v a)) ≤
      ∑ a ∈ s, u a * Real.log (u a / v a) := by
  by_cases hU0 : ∑ a ∈ s, u a = 0
  · have hUa : ∀ a ∈ s, u a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hu).mp hU0
    have hRHS : ∑ a ∈ s, u a * Real.log (u a / v a) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rw [hUa a ha, zero_mul]
    simp [hU0, hRHS]
  · by_cases hV0 : ∑ a ∈ s, v a = 0
    · exact absurd (sum_eq_zero_of_support s u v hv hsupp hV0) hU0
    · have hUpos : 0 < ∑ a ∈ s, u a :=
        lt_of_le_of_ne (Finset.sum_nonneg (fun a ha => hu a ha))
          (fun h => hU0 h.symm)
      have hVpos : 0 < ∑ a ∈ s, v a :=
        lt_of_le_of_ne (Finset.sum_nonneg (fun a ha => hv a ha))
          (fun h => hV0 h.symm)
      have hpoint : ∀ a ∈ s, u a * Real.log ((∑ a ∈ s, u a) / (∑ a ∈ s, v a)) +
          (u a - ((∑ a ∈ s, u a) / (∑ a ∈ s, v a)) * v a) ≤
          u a * Real.log (u a / v a) := by
        intro a ha
        by_cases hu0 : u a = 0
        · have hWv : (0:ℝ) ≤ ((∑ a ∈ s, u a) / (∑ a ∈ s, v a)) * v a :=
            mul_nonneg (le_of_lt (div_pos hUpos hVpos)) (hv a ha)
          simp only [hu0, zero_mul, zero_add]
          linarith [hWv]
        · have hu' : 0 < u a := lt_of_le_of_ne (hu a ha) (fun h => hu0 h.symm)
          have hv' : 0 < v a := by
            apply lt_of_le_of_ne (hv a ha)
            intro h
            exact hu0 (hsupp a ha h.symm)
          set t : ℝ := (v a * (∑ a ∈ s, u a)) / (u a * (∑ a ∈ s, v a)) with ht
          have htpos : 0 < t := by
            rw [ht]
            exact div_pos (mul_pos hv' hUpos) (mul_pos hu' hVpos)
          have hlog := Real.log_le_sub_one_of_pos htpos
          have e1 : Real.log t =
              Real.log (v a * (∑ a ∈ s, u a)) - Real.log (u a * (∑ a ∈ s, v a)) := by
            rw [ht]
            exact Real.log_div (mul_ne_zero hv'.ne' hUpos.ne')
              (mul_ne_zero hu'.ne' hVpos.ne')
          have e2 : Real.log (v a * (∑ a ∈ s, u a)) =
              Real.log (v a) + Real.log (∑ a ∈ s, u a) :=
            Real.log_mul hv'.ne' hUpos.ne'
          have e3 : Real.log (u a * (∑ a ∈ s, v a)) =
              Real.log (u a) + Real.log (∑ a ∈ s, v a) :=
            Real.log_mul hu'.ne' hVpos.ne'
          have e4 : Real.log (u a / v a) = Real.log (u a) - Real.log (v a) :=
            Real.log_div hu'.ne' hv'.ne'
          have e5 : Real.log ((∑ a ∈ s, u a) / (∑ a ∈ s, v a)) =
              Real.log (∑ a ∈ s, u a) - Real.log (∑ a ∈ s, v a) :=
            Real.log_div hUpos.ne' hVpos.ne'
          have ekey : Real.log (u a / v a) =
              Real.log ((∑ a ∈ s, u a) / (∑ a ∈ s, v a)) - Real.log t := by
            linarith [e1, e2, e3, e4, e5]
          have hut : u a * t = ((∑ a ∈ s, u a) / (∑ a ∈ s, v a)) * v a := by
            rw [ht]
            have h1 : u a * (∑ a ∈ s, v a) ≠ 0 :=
              mul_ne_zero hu'.ne' hVpos.ne'
            have h2 : (∑ a ∈ s, v a) ≠ 0 := hVpos.ne'
            have h3 : u a ≠ 0 := hu'.ne'
            field_simp
          have hmul : u a * Real.log t ≤ u a * (t - 1) :=
            mul_le_mul_of_nonneg_left hlog (le_of_lt hu')
          have hmul2 : u a * Real.log t ≤
              ((∑ a ∈ s, u a) / (∑ a ∈ s, v a)) * v a - u a := by
            calc u a * Real.log t ≤ u a * (t - 1) := hmul
              _ = u a * t - u a := by ring
              _ = ((∑ a ∈ s, u a) / (∑ a ∈ s, v a)) * v a - u a := by rw [hut]
          rw [ekey]
          have hexpand : u a * (Real.log ((∑ a ∈ s, u a) / (∑ a ∈ s, v a)) -
              Real.log t) = u a * Real.log ((∑ a ∈ s, u a) / (∑ a ∈ s, v a)) -
              u a * Real.log t := by ring
          rw [hexpand]
          linarith [hmul2]
      have hsum := Finset.sum_le_sum hpoint
      rw [Finset.sum_add_distrib] at hsum
      have hUC : ∑ a ∈ s, u a * Real.log ((∑ a ∈ s, u a) / (∑ a ∈ s, v a)) =
          (∑ a ∈ s, u a) * Real.log ((∑ a ∈ s, u a) / (∑ a ∈ s, v a)) :=
        (Finset.sum_mul s u _).symm
      have hWV : ∑ a ∈ s, (u a - ((∑ a ∈ s, u a) / (∑ a ∈ s, v a)) * v a) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
          div_mul_cancel₀ (∑ a ∈ s, u a) hVpos.ne', sub_self]
      rw [hUC, hWV, add_zero] at hsum
      exact hsum

private theorem binary_pinsker_r0 (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    2 * (0 - s) ^ 2 ≤
      0 * Real.log (0 / s) + (1 - 0) * Real.log ((1 - 0) / (1 - s)) :=
  MathlibExt.InformationTheory.Pinsker.binary_pinsker_of_mem_Icc (u := 0) (v := s)
    (by norm_num) (by norm_num) hs0 hs1

private theorem binary_pinsker_r1 (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    2 * (1 - s) ^ 2 ≤
      1 * Real.log (1 / s) + (1 - 1) * Real.log ((1 - 1) / (1 - s)) :=
  MathlibExt.InformationTheory.Pinsker.binary_pinsker_of_mem_Icc (u := 1) (v := s)
    (by norm_num) (by norm_num) hs0 hs1

/-- Binary Pinsker in the strictly interior case, from the Csiszar-Kullback-Pinsker
inequality applied to the two-point vectors `(r, 1 - r)` and `(s, 1 - s)`. -/
private theorem binary_pinsker_main (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    2 * (r - s) ^ 2 ≤
      r * Real.log (r / s) + (1 - r) * Real.log ((1 - r) / (1 - s)) := by
  have h := MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker
    ![r, 1 - r] ![s, 1 - s]
    (fun i => by fin_cases i <;> simp <;> linarith)
    (fun i => by fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_two])
    (by simp [Fin.sum_univ_two])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have habs : |1 - r - (1 - s)| = |r - s| := by
    rw [show 1 - r - (1 - s) = -(r - s) by ring, abs_neg]
  rw [habs, ← two_mul, mul_pow, sq_abs] at h
  linarith [h]

private theorem binary_pinsker (r s : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h0 : s = 0 → r = 0) (h1 : s = 1 → r = 1) :
    2 * (r - s) ^ 2 ≤
      r * Real.log (r / s) + (1 - r) * Real.log ((1 - r) / (1 - s)) := by
  by_cases hs0' : s = 0
  · subst hs0'
    have hr : r = 0 := h0 rfl
    subst hr
    simp [Real.log_one]
  · by_cases hs1' : s = 1
    · subst hs1'
      have hr : r = 1 := h1 rfl
      subst hr
      simp [Real.log_one]
    · have hs0pos : 0 < s := lt_of_le_of_ne hs0 (fun h => hs0' h.symm)
      have hs1pos : s < 1 := lt_of_le_of_ne hs1 hs1'
      by_cases hr0' : r = 0
      · subst hr0'
        exact binary_pinsker_r0 s hs0pos hs1pos
      · by_cases hr1' : r = 1
        · subst hr1'
          exact binary_pinsker_r1 s hs0pos hs1pos
        · exact binary_pinsker_main r
            (lt_of_le_of_ne hr0 (fun h => hr0' h.symm))
            (lt_of_le_of_ne hr1 hr1') s hs0pos hs1pos

/-- Le Cam's bound in KL form: for two distributions on a finite
type, any test's two error probabilities sum to at least
`1 - √(KL / 2)` (Pinsker applied to Le Cam's two-point bound).
The decision `δ a = true` chooses `q`, and `δ a = false` chooses `p`,
so the error sum is `p[δ = true] + q[δ = false]`.
Assumes `q` dominates `p` pointwise, so `klDiv` is finite and
its real value is the KL sum. -/
theorem lecam_kl {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p q : PMF α) (δ : α → Bool)
    (hsupp : ∀ a, (q a) = 0 → (p a) = 0) :
    1 - Real.sqrt ((InformationTheory.klDiv p.toMeasure q.toMeasure).toReal / 2) ≤
      (∑ a ∈ Finset.univ.filter (fun a => δ a = true), (p a).toReal) +
        (∑ a ∈ Finset.univ.filter (fun a => δ a = false), (q a).toReal) := by
  set A : Finset α := Finset.univ.filter (fun a => δ a = true) with hA
  set B : Finset α := Finset.univ.filter (fun a => δ a = false) with hB
  have hBA : Finset.univ.filter (fun a => ¬ δ a = true) = B := by
    rw [hB]
    apply Finset.filter_congr
    intro a _
    cases δ a <;> simp
  have hsuppR : ∀ a : α, (q a).toReal = 0 → (p a).toReal = 0 :=
    fun a h => pmf_toReal_support p q hsupp a h
  have hsplit_kl : (∑ a ∈ A, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) +
      (∑ a ∈ B, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) =
        (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => δ a = true)
      (fun a => (p a).toReal * Real.log ((p a).toReal / (q a).toReal))
    rw [hBA, ← hA] at h
    have hkl : (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal =
        ∑ a ∈ Finset.univ,
          (p a).toReal * Real.log ((p a).toReal / (q a).toReal) :=
      InformationTheory.toReal_klDiv_toMeasure hsupp
    rw [hkl]
    exact h
  have hsplit : ∀ r : PMF α, (∑ a ∈ A, (r a).toReal) + (∑ a ∈ B, (r a).toReal) = 1 := by
    intro r
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => δ a = true)
      (fun a => (r a).toReal)
    rw [hBA, ← hA, pmf_toReal_sum_one r] at h
    exact h
  have hrC_eq : (∑ a ∈ B, (p a).toReal) = 1 - (∑ a ∈ A, (p a).toReal) := by
    linarith [hsplit p]
  have hsC_eq : (∑ a ∈ B, (q a).toReal) = 1 - (∑ a ∈ A, (q a).toReal) := by
    linarith [hsplit q]
  have hnonneg : ∀ (r : PMF α) (S : Finset α), (0:ℝ) ≤ ∑ a ∈ S, (r a).toReal :=
    fun r S => Finset.sum_nonneg (fun a _ => ENNReal.toReal_nonneg)
  have hr1 : (∑ a ∈ A, (p a).toReal) ≤ 1 := by linarith [hsplit p, hnonneg p B]
  have hs1 : (∑ a ∈ A, (q a).toReal) ≤ 1 := by linarith [hsplit q, hnonneg q B]
  have hsupp0 : (∑ a ∈ A, (q a).toReal) = 0 → (∑ a ∈ A, (p a).toReal) = 0 :=
    sum_eq_zero_of_support A (fun a => (p a).toReal) (fun a => (q a).toReal)
      (fun a _ => ENNReal.toReal_nonneg) (fun a _ h => hsuppR a h)
  have hsupp1 : (∑ a ∈ A, (q a).toReal) = 1 → (∑ a ∈ A, (p a).toReal) = 1 := by
    intro hs
    have hsC : (∑ a ∈ B, (q a).toReal) = 0 := by linarith [hsplit q, hs]
    have hrC : (∑ a ∈ B, (p a).toReal) = 0 :=
      sum_eq_zero_of_support B (fun a => (p a).toReal) (fun a => (q a).toReal)
        (fun a _ => ENNReal.toReal_nonneg) (fun a _ h => hsuppR a h) hsC
    linarith [hsplit p, hrC]
  have hlogA := log_sum_ineq A (fun a => (p a).toReal) (fun a => (q a).toReal)
    (fun a _ => ENNReal.toReal_nonneg) (fun a _ => ENNReal.toReal_nonneg)
    (fun a _ h => hsuppR a h)
  have hlogB := log_sum_ineq B (fun a => (p a).toReal) (fun a => (q a).toReal)
    (fun a _ => ENNReal.toReal_nonneg) (fun a _ => ENNReal.toReal_nonneg)
    (fun a _ h => hsuppR a h)
  rw [hrC_eq, hsC_eq] at hlogB
  have hdp : (∑ a ∈ A, (p a).toReal) *
      Real.log ((∑ a ∈ A, (p a).toReal) / (∑ a ∈ A, (q a).toReal)) +
      (1 - (∑ a ∈ A, (p a).toReal)) *
      Real.log ((1 - (∑ a ∈ A, (p a).toReal)) / (1 - (∑ a ∈ A, (q a).toReal))) ≤
      (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal := by
    have hadd := add_le_add hlogA hlogB
    rwa [hsplit_kl] at hadd
  have hpin := binary_pinsker (∑ a ∈ A, (p a).toReal) (∑ a ∈ A, (q a).toReal)
    (hnonneg p A) hr1 (hnonneg q A) hs1 hsupp0 hsupp1
  have h2 : 2 * ((∑ a ∈ A, (p a).toReal) - (∑ a ∈ A, (q a).toReal)) ^ 2 ≤
      (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal := le_trans hpin hdp
  have hsq : ((∑ a ∈ A, (p a).toReal) - (∑ a ∈ A, (q a).toReal)) ^ 2 ≤
      (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal / 2 := by linarith [h2]
  have habs : |(∑ a ∈ A, (p a).toReal) - (∑ a ∈ A, (q a).toReal)| ≤
      Real.sqrt ((InformationTheory.klDiv p.toMeasure q.toMeasure).toReal / 2) := by
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs] at h
  have hneg : -((∑ a ∈ A, (p a).toReal) - (∑ a ∈ A, (q a).toReal)) ≤
      Real.sqrt ((InformationTheory.klDiv p.toMeasure q.toMeasure).toReal / 2) :=
    le_trans (neg_le_abs _) habs
  rw [hsC_eq]
  linarith [hneg]
