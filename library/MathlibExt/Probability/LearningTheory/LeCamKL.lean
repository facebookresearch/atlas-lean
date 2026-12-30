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

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.InformationTheory.LogSum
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

private theorem pmf_toReal_support {α : Type*} (p q : PMF α)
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
  have h := Real.sum_mul_log_sum_div_sum_le_sum_mul_log_div (s.filter fun a => v a ≠ 0) u v
    (fun a ha => hu a (mem_filter.mp ha).1)
    (fun a ha => (hv a (mem_filter.mp ha).1).lt_of_ne (mem_filter.mp ha).2.symm)
  rwa [sum_filter_of_ne (f := u) (fun a ha => mt (hsupp a ha)), sum_filter_ne_zero,
    sum_filter_of_ne (fun a ha hne => mt (hsupp a ha) (left_ne_zero_of_mul hne))] at h

private theorem binary_pinsker (r s : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h0 : s = 0 → r = 0) (h1 : s = 1 → r = 1) :
    2 * (r - s) ^ 2 ≤
      r * Real.log (r / s) + (1 - r) * Real.log ((1 - r) / (1 - s)) := by
  rcases hs0.eq_or_lt with hs | hs
  · simp [h0 hs.symm, ← hs]
  rcases hs1.eq_or_lt with ht | ht
  · simp [h1 ht, ht]
  exact MathlibExt.InformationTheory.Pinsker.binary_pinsker_of_mem_Icc hr0 hr1 hs ht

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
