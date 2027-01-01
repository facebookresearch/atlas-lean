/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.WithDensity
import MathlibExt.MeasureTheory.Measure.MomentDeterminacy

/-!
# Laplace transforms determine measures and functions on the half-line

A finite measure on `[0, ∞)` is determined by the integrals of `t ↦ e^{-n t}`, `n = 0, 1, …`, and a
continuous function on `[0, ∞)` by its Laplace transform on a half-line of real parameters.

## Main results

* `MeasureTheory.ext_of_forall_integral_exp_neg_natCast_mul_eq`: the case of measures.
* `MeasureTheory.eq_of_forall_integral_exp_neg_mul_eq`: the case of functions.
-/

public section

open Set Filter
open scoped Topology

namespace MeasureTheory

-- Two finite measures on `ℝ` that do not charge `(-∞, 0)` and have the same integrals of
-- `t ↦ e^{-n t}`, `n = 0, 1, …`, are equal.
theorem ext_of_forall_integral_exp_neg_natCast_mul_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0)
    (h : ∀ n : ℕ, ∫ t, Real.exp (-(n * t)) ∂μ = ∫ t, Real.exp (-(n * t)) ∂ν) : μ = ν := by
  have hc : Continuous fun t : ℝ ↦ Real.exp (-t) := by fun_prop
  have hinj : Function.Injective fun t : ℝ ↦ Real.exp (-t) := fun s t hst ↦
    neg_injective (Real.exp_injective hst)
  have hemb : MeasurableEmbedding fun t : ℝ ↦ Real.exp (-t) :=
    hc.measurableEmbedding hinj
  have hsupp : ∀ ρ : Measure ℝ, ρ (Iio 0) = 0 →
      ρ.map (fun t : ℝ ↦ Real.exp (-t)) (Icc 0 1)ᶜ = 0 := by
    intro ρ hρ
    rw [hemb.map_apply]
    refine measure_mono_null (fun t ht ↦ ?_) hρ
    simp only [mem_preimage, mem_compl_iff, mem_Icc, not_and, not_le] at ht
    have := ht (Real.exp_pos _).le
    simpa using Real.one_lt_exp_iff.1 this
  refine hemb.map_injective (ext_of_forall_integral_pow_eq_of_compl_Icc (hsupp μ hμ) (hsupp ν hν)
    fun n ↦ ?_)
  rw [hemb.integral_map, hemb.integral_map]
  simp_rw [← Real.exp_nat_mul, mul_neg]
  exact h n

private lemma eq_of_forall_integral_exp_neg_mul_eq_of_nonneg {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hg0 : ∀ t, 0 ≤ t → 0 ≤ g t) {x₀ : ℝ}
    (hfi : ∀ x, x₀ < x → IntegrableOn (fun t ↦ Real.exp (-(x * t)) * f t) (Ioi 0))
    (hgi : ∀ x, x₀ < x → IntegrableOn (fun t ↦ Real.exp (-(x * t)) * g t) (Ioi 0))
    (h : ∀ x, x₀ < x → ∫ t in Ioi 0, Real.exp (-(x * t)) * f t =
      ∫ t in Ioi 0, Real.exp (-(x * t)) * g t) {t : ℝ} (ht : 0 ≤ t) : f t = g t := by
  set x₁ := x₀ + 1 with hx₁
  -- The finite measure with density `e^{-x₁ t} k t` on `(0, ∞)`.
  set M : (ℝ → ℝ) → Measure ℝ := fun k ↦
    (volume.restrict (Ioi 0)).withDensity fun t ↦ ENNReal.ofReal (Real.exp (-(x₁ * t)) * k t)
    with hM
  have hfin : ∀ k : ℝ → ℝ, IntegrableOn (fun t ↦ Real.exp (-(x₁ * t)) * k t) (Ioi 0) →
      IsFiniteMeasure (M k) := fun k hk ↦ isFiniteMeasure_withDensity_ofReal hk.2
  have hzero : ∀ k : ℝ → ℝ, M k (Iio 0) = 0 := fun k ↦ by
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi]
    simp
  have hint : ∀ k : ℝ → ℝ, (∀ t, 0 ≤ t → 0 ≤ k t) →
      IntegrableOn (fun t ↦ Real.exp (-(x₁ * t)) * k t) (Ioi 0) → ∀ n : ℕ,
      ∫ t, Real.exp (-(n * t)) ∂(M k) =
        ∫ t in Ioi 0, Real.exp (-((x₁ + n) * t)) * k t := by
    intro k hk0 hki n
    rw [hM]
    simp only
    rw [integral_withDensity_eq_integral_toReal_smul₀ hki.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun t ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (hk0 t (le_of_lt ht))),
      show -((x₁ + n) * t) = -(x₁ * t) + -(n * t) by ring, Real.exp_add]
    ring
  have hx₁' : x₀ < x₁ := by linarith
  have hfM := hfin f (hfi x₁ hx₁')
  have hgM := hfin g (hgi x₁ hx₁')
  have hMeq : M f = M g := by
    refine ext_of_forall_integral_exp_neg_natCast_mul_eq (hzero f) (hzero g) fun n ↦ ?_
    rw [hint f hf0 (hfi x₁ hx₁') n, hint g hg0 (hgi x₁ hx₁') n]
    exact h _ (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
  have hae : f =ᵐ[volume.restrict (Ioi 0)] g := by
    have h1 := (withDensity_eq_iff (hfi x₁ hx₁').aemeasurable.ennreal_ofReal
      (hgi x₁ hx₁').aemeasurable.ennreal_ofReal
      (by
        have h2 := (hfi x₁ hx₁').2
        have h3 := hfM.measure_univ_lt_top
        rw [hM] at h3
        simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h3
        exact h3.ne)).1 hMeq
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioi] with t ht1 ht2
    have ht0 : 0 ≤ t := le_of_lt ht2
    rw [ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (Real.exp_pos _).le (hf0 t ht0))
      (mul_nonneg (Real.exp_pos _).le (hg0 t ht0))] at ht1
    exact mul_left_cancel₀ (Real.exp_pos _).ne' ht1
  have hEq : EqOn f g (Ioi 0) := Measure.eqOn_open_of_ae_eq hae isOpen_Ioi
    (hf.mono Ioi_subset_Ici_self) (hg.mono Ioi_subset_Ici_self)
  exact hEq.of_subset_closure hf hg Ioi_subset_Ici_self (by rw [closure_Ioi]) ht

-- Two functions that are continuous on `[0, ∞)`, and whose Laplace transforms converge absolutely
-- and agree on a half-line `(x₀, ∞)`, are equal on `[0, ∞)`.
theorem eq_of_forall_integral_exp_neg_mul_eq {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hg : ContinuousOn g (Ici 0)) {x₀ : ℝ}
    (hfi : ∀ x, x₀ < x → IntegrableOn (fun t ↦ Real.exp (-(x * t)) * f t) (Ioi 0))
    (hgi : ∀ x, x₀ < x → IntegrableOn (fun t ↦ Real.exp (-(x * t)) * g t) (Ioi 0))
    (h : ∀ x, x₀ < x → ∫ t in Ioi 0, Real.exp (-(x * t)) * f t =
      ∫ t in Ioi 0, Real.exp (-(x * t)) * g t) {t : ℝ} (ht : 0 ≤ t) : f t = g t := by
  -- Compare the positive and the negative part of `f - g`.
  have hi : ∀ x, x₀ < x → IntegrableOn (fun t ↦ Real.exp (-(x * t)) * (f t - g t)) (Ioi 0) :=
    fun x hx ↦ by
      simp only [mul_sub]
      exact (hfi x hx).sub (hgi x hx)
  have hp : ∀ x t : ℝ, Real.exp (-(x * t)) * max (f t - g t) 0 =
      max (Real.exp (-(x * t)) * (f t - g t)) 0 := fun x t ↦ by
    rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero]
  have hn : ∀ x t : ℝ, Real.exp (-(x * t)) * max (-(f t - g t)) 0 =
      max (-(Real.exp (-(x * t)) * (f t - g t))) 0 := fun x t ↦ by
    rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero, mul_neg]
  have key : max (f t - g t) 0 = max (-(f t - g t)) 0 := by
    refine eq_of_forall_integral_exp_neg_mul_eq_of_nonneg (x₀ := x₀)
      (f := fun t ↦ max (f t - g t) 0) (g := fun t ↦ max (-(f t - g t)) 0)
      (by fun_prop) (by fun_prop)
      (fun t _ ↦ le_max_right _ _) (fun t _ ↦ le_max_right _ _)
      (fun x hx ↦ by simp only [hp]; exact (hi x hx).pos_part)
      (fun x hx ↦ by simp only [hn]; exact (hi x hx).neg_part) (fun x hx ↦ ?_) ht
    simp only [hp, hn]
    rw [← sub_eq_zero, ← integral_sub (hi x hx).pos_part (hi x hx).neg_part]
    simp only [max_zero_sub_max_neg_zero_eq_self, mul_sub]
    rw [integral_sub (hfi x hx) (hgi x hx), h x hx, sub_self]
  have h0 := max_zero_sub_max_neg_zero_eq_self (f t - g t)
  rw [key, sub_self] at h0
  exact sub_eq_zero.1 h0.symm

end MeasureTheory
