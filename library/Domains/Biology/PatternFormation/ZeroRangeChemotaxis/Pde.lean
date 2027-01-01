/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Static

import Mathlib.Tactic

/-!
# A priori estimates for the limit equation

Weak solutions of the limit equation that are essentially bounded at each time have a fugacity that
is square integrable in space and time on each finite time interval `(0, T]`.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology UnitAddTorus
open scoped ENNReal Real

variable {d K : ℕ}

/-- A density `ρ` and a fugacity `Ψ`, functions of time and of a point of the torus, that are
jointly measurable and nonnegative, with `Ψ ≤ b gs ρ` and `ρ ≤ Ψ / (a g0)`; `ρ` is essentially
bounded at each time, and `∂ₜρ = ΔΨ` holds from time `0` on, in the weak sense against each real
Fourier mode. -/
structure LimitSol (d : ℕ) (a b gs g0 : ℝ) (ρ Ψ : ℝ → Torus d → ℝ) : Prop where
  /-- The density is jointly measurable in time and space. -/
  measρ : Measurable fun z : ℝ × Torus d => ρ z.1 z.2
  /-- The fugacity is jointly measurable in time and space. -/
  measΨ : Measurable fun z : ℝ × Torus d => Ψ z.1 z.2
  /-- The density is nonnegative. -/
  ρ_nonneg : ∀ s u, 0 ≤ ρ s u
  /-- The fugacity is nonnegative. -/
  Ψ_nonneg : ∀ s u, 0 ≤ Ψ s u
  /-- The fugacity is at most `b * gs` times the density. -/
  Ψ_le : ∀ s u, Ψ s u ≤ b * gs * ρ s u
  /-- The density is at most the fugacity over `a * g0`. -/
  ρ_le : ∀ s u, ρ s u ≤ Ψ s u / (a * g0)
  /-- The density is essentially bounded at each time. -/
  bdd : ∀ s, ∃ C, ∀ᵐ u ∂torusVolume d, ρ s u ≤ C
  /-- The limit equation holds in the weak sense against each real Fourier mode. -/
  weak : ∀ (k : Fin d → ℤ) (σ : Bool) (t : ℝ), 0 ≤ t →
    ∫ u, mode k σ u * ρ t u ∂torusVolume d = ∫ u, mode k σ u * ρ 0 u ∂torusVolume d -
      symb k * ∫ s in (0)..t, ∫ u, mode k σ u * Ψ s u ∂torusVolume d

/-- The mode of index `0` with `σ = true` is the constant `1`. -/
theorem mode_zero_true (u : Torus d) : mode 0 true u = 1 := by
  rw [mode_true, mFourier_zero]; simp

/-- The mode of index `0` with `σ = false` is the constant `0`. -/
theorem mode_zero_false (u : Torus d) : mode 0 false u = 0 := by
  rw [mode_false, mFourier_zero]; simp

/-- The Fejér weight of a frequency `k₀` is the smoothing of `mode k₀ true` at `0`. -/
theorem sum_freq_eq (K : ℕ) (k₀ : Fin d → ℤ) :
    (1 / K : ℝ) ^ d * ∑ P : Fin d → Fin K × Fin K, (if freq P = k₀ then (1 : ℝ) else 0) =
      smooth K (mode k₀ true) 0 := by
  have h1 : ((smooth K (mode k₀ true) 0 : ℝ) : ℂ).re =
      (((1 / K : ℂ) ^ d * ∑ P : Fin d → Fin K × Fin K, if freq P = k₀ then (1 : ℂ) else 0)).re := by
    have h2 : ∫ w, (fejer K w : ℂ) * (starRingEnd ℂ) (mFourier k₀ w) ∂torusVolume d =
        (1 / K : ℂ) ^ d * ∑ P : Fin d → Fin K × Fin K, if freq P = k₀ then (1 : ℂ) else 0 := by
      have h3 : ∀ w : Torus d, (fejer K w : ℂ) * (starRingEnd ℂ) (mFourier k₀ w) =
          (1 / K : ℂ) ^ d * ∑ P : Fin d → Fin K × Fin K, mFourier (freq P - k₀) w := by
        intro w
        rw [fejer_eq, mul_assoc, Finset.sum_mul]
        simp only [mFourier_mul_conj]
      simp only [h3]
      rw [integral_const_mul, integral_finsetSum _ fun P _ =>
        integrable_of_continuous (mFourier _).continuous]
      congr 1
      refine Finset.sum_congr rfl fun P _ => ?_
      split_ifs with h
      · simp [h, mFourier_zero]
      · exact integral_mFourier (sub_ne_zero.2 h)
    rw [← h2, Complex.ofReal_re]
    have h4 := integral_re (μ := torusVolume d) (𝕜 := ℂ)
      (f := fun w => (fejer K w : ℂ) * (starRingEnd ℂ) (mFourier k₀ w))
      (integrable_of_continuous (by have := continuous_fejer (d := d) K; fun_prop))
    simp only [RCLike.re_eq_complex_re] at h4
    rw [← h4, smooth]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [zero_sub, fejer_neg, mode_true, Complex.re_ofReal_mul, Complex.conj_re]
  rw [Complex.ofReal_re] at h1
  rw [h1]
  have h5 : ((1 / K : ℂ) ^ d * ∑ P : Fin d → Fin K × Fin K, if freq P = k₀ then (1 : ℂ) else 0) =
      (((1 / K : ℝ) ^ d * ∑ P : Fin d → Fin K × Fin K, (if freq P = k₀ then (1 : ℝ) else 0) : ℝ) :
        ℂ) := by
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs <;> simp
  rw [h5, Complex.ofReal_re]

/-- For `K > 0`, `fejerSum` of the terms `c` at `k = 0` and `0` elsewhere is `2 * c`. -/
theorem fejerSum_ite_eq_zero (hK : 0 < K) (c : ℝ) :
    fejerSum d K (fun k _ => if k = 0 then c else 0) = 2 * c := by
  have h1 := sum_freq_eq (d := d) K 0
  have h2 : smooth K (mode (0 : Fin d → ℤ) true) 0 = 1 := by
    have : (fun u : Torus d => mode (0 : Fin d → ℤ) true u) = fun _ => (1 : ℝ) :=
      funext mode_zero_true
    change smooth K (fun u : Torus d => mode (0 : Fin d → ℤ) true u) 0 = 1
    rw [this, smooth_const hK]
  rw [h2] at h1
  have h3 : fejerSum d K (fun k _ => if k = 0 then c else 0) = 2 * c * ((1 / K : ℝ) ^ d *
      ∑ P : Fin d → Fin K × Fin K, (if freq P = 0 then (1 : ℝ) else 0)) := by
    simp only [fejerSum, Fintype.sum_bool, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs <;> ring
  rw [h3, h1, mul_one]

namespace LimitSol

variable {a b gs g0 : ℝ} {ρ Ψ : ℝ → Torus d → ℝ}

/-- The density of a `LimitSol` is measurable in space at each time. -/
theorem meas_ρ (h : LimitSol d a b gs g0 ρ Ψ) (s : ℝ) : Measurable (ρ s) :=
  h.measρ.comp measurable_prodMk_left

/-- The fugacity of a `LimitSol` is measurable in space at each time. -/
theorem meas_Ψ (h : LimitSol d a b gs g0 ρ Ψ) (s : ℝ) : Measurable (Ψ s) :=
  h.measΨ.comp measurable_prodMk_left

/-- The density of a `LimitSol` is integrable at each time. -/
theorem int_ρ (h : LimitSol d a b gs g0 ρ Ψ) (s : ℝ) : Integrable (ρ s) (torusVolume d) := by
  obtain ⟨C, hC⟩ := h.bdd s
  exact Integrable.of_bound (h.meas_ρ s).aestronglyMeasurable C (hC.mono fun u hu => by
    rwa [Real.norm_eq_abs, abs_of_nonneg (h.ρ_nonneg s u)])

/-- If `0 ≤ b * gs`, the fugacity of a `LimitSol` is essentially bounded at each time. -/
theorem bddΨ (h : LimitSol d a b gs g0 ρ Ψ) (hb : 0 ≤ b * gs) (s : ℝ) :
    ∃ C, ∀ᵐ u ∂torusVolume d, Ψ s u ≤ C := by
  obtain ⟨C, hC⟩ := h.bdd s
  exact ⟨b * gs * C, hC.mono fun u hu => (h.Ψ_le s u).trans (mul_le_mul_of_nonneg_left hu hb)⟩

private theorem int_Ψ (h : LimitSol d a b gs g0 ρ Ψ) (s : ℝ) : Integrable (Ψ s) (torusVolume d) :=
  ((h.int_ρ s).const_mul (b * gs)).mono' (h.meas_Ψ s).aestronglyMeasurable
    (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h.Ψ_nonneg s u)]; exact h.Ψ_le s u)

private theorem mass_eq (h : LimitSol d a b gs g0 ρ Ψ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u, ρ t u ∂torusVolume d = ∫ u, ρ 0 u ∂torusVolume d := by
  have := h.weak 0 true t ht
  simpa only [mode_zero_true, one_mul, symb_zero, zero_mul, sub_zero] using this

/-- The initial density of a `LimitSol` has a nonnegative integral. -/
theorem mass_nonneg' (h : LimitSol d a b gs g0 ρ Ψ) : 0 ≤ ∫ u, ρ 0 u ∂torusVolume d :=
  integral_nonneg fun u => h.ρ_nonneg 0 u

private theorem abs_integral_mode_mul_le {f : Torus d → ℝ} (hf : Integrable f (torusVolume d))
    (hf0 : ∀ u, 0 ≤ f u) (k : Fin d → ℤ) (σ : Bool) :
    |∫ u, mode k σ u * f u ∂torusVolume d| ≤ ∫ u, f u ∂torusVolume d := by
  refine abs_integral_le_integral_abs.trans (integral_mono (integrable_mode_mul k σ hf).abs hf
    fun u => ?_)
  simp only
  rw [abs_mul, abs_of_nonneg (hf0 u)]
  exact mul_le_of_le_one_left (hf0 u) (abs_mode_le k σ u)

/-- For `t ≥ 0`, the modes of `ρ t` are at most the integral of `ρ 0` in absolute value. -/
theorem abs_coef_ρ_le (h : LimitSol d a b gs g0 ρ Ψ) (k : Fin d → ℤ) (σ : Bool) {t : ℝ}
    (ht : 0 ≤ t) :
    |∫ u, mode k σ u * ρ t u ∂torusVolume d| ≤ ∫ u, ρ 0 u ∂torusVolume d :=
  (abs_integral_mode_mul_le (h.int_ρ t) (h.ρ_nonneg t) k σ).trans_eq (h.mass_eq ht)

private theorem integral_Ψ_le (h : LimitSol d a b gs g0 ρ Ψ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u, Ψ t u ∂torusVolume d ≤ b * gs * ∫ u, ρ 0 u ∂torusVolume d := by
  rw [← h.mass_eq ht, ← integral_const_mul]
  exact integral_mono (h.int_Ψ t) ((h.int_ρ t).const_mul _) (h.Ψ_le t)

/-- For `t ≥ 0`, the modes of `Ψ t` are at most `b * gs * ∫ ρ 0` in absolute value. -/
theorem abs_coef_Ψ_le (h : LimitSol d a b gs g0 ρ Ψ) (k : Fin d → ℤ) (σ : Bool) {t : ℝ}
    (ht : 0 ≤ t) :
    |∫ u, mode k σ u * Ψ t u ∂torusVolume d| ≤ b * gs * ∫ u, ρ 0 u ∂torusVolume d :=
  (abs_integral_mode_mul_le (h.int_Ψ t) (h.Ψ_nonneg t) k σ).trans (h.integral_Ψ_le ht)

/-- The space integral of a jointly measurable function is measurable in time. -/
theorem measurable_integral {f : ℝ → Torus d → ℝ}
    (hf : Measurable fun z : ℝ × Torus d => f z.1 z.2) :
    Measurable fun s => ∫ u, f s u ∂torusVolume d :=
  (hf.stronglyMeasurable.integral_prod_right (ν := torusVolume d)).measurable

private theorem meas_mode_mul {f : ℝ → Torus d → ℝ}
    (hf : Measurable fun z : ℝ × Torus d => f z.1 z.2) (k : Fin d → ℤ) (σ : Bool) :
    Measurable fun z : ℝ × Torus d => mode k σ z.2 * f z.1 z.2 :=
  ((mode k σ).continuous.measurable.comp measurable_snd).mul hf

/-- A measurable function bounded on `(0, T]`, where `T ≥ 0`, is integrable on `[0, T]`. -/
theorem intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {C T : ℝ} (hT : 0 ≤ T)
    (hC : ∀ s ∈ Ioc 0 T, |f s| ≤ C) : IntervalIntegrable f volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  refine Measure.integrableOn_of_bounded (M := C) (by simp) hf.aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hC)

/-- The modes of the fugacity of a `LimitSol` are integrable in time on `[0, T]`. -/
theorem intervalIntegrable_coef_Ψ (h : LimitSol d a b gs g0 ρ Ψ) (k : Fin d → ℤ) (σ : Bool)
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun s => ∫ u, mode k σ u * Ψ s u ∂torusVolume d) volume 0 T :=
  intervalIntegrable_of_bdd (measurable_integral (meas_mode_mul h.measΨ k σ)) hT
    fun _ hs => h.abs_coef_Ψ_le k σ hs.1.le

/-- For `K > 0`, an almost everywhere upper bound of an integrable function bounds its smoothing. -/
theorem smooth_le_of_ae (hK : 0 < K) {f : Torus d → ℝ} (hf : Integrable f (torusVolume d)) {A : ℝ}
    (hA : ∀ᵐ u ∂torusVolume d, f u ≤ A) (u : Torus d) : smooth K f u ≤ A := by
  rw [← smooth_const hK A u]
  exact integral_mono_ae (integrable_fejer_mul K hf u)
    (integrable_fejer_mul K (integrable_const A) u)
    (hA.mono fun w hw => mul_le_mul_of_nonneg_left hw (fejer_nonneg _ _))

-- Uniform bound for the space-time pairing of the density with its smoothed fugacity.
private theorem exists_integral_pair_le (h : LimitSol d a b gs g0 ρ Ψ) (hb : 0 ≤ b * gs) {T : ℝ}
    (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 0 < K →
      ∫ s in (0)..T, ∫ u, ρ s u * smooth K (Ψ s) u ∂torusVolume d ≤ C := by
  obtain ⟨M, hM⟩ := h.bdd 0
  set m₀ := ∫ u, ρ 0 u ∂torusVolume d
  have hm₀ : 0 ≤ m₀ := h.mass_nonneg'
  have hM0 : 0 ≤ M := by
    obtain ⟨u, hu⟩ := hM.exists
    exact (h.ρ_nonneg 0 u).trans hu
  refine ⟨1 / 2 * (M * m₀) + 2 * (T * (m₀ * (b * gs * m₀))), by positivity, fun K hK => ?_⟩
  set r : (Fin d → ℤ) → Bool → ℝ → ℝ := fun k σ s => ∫ u, mode k σ u * ρ s u ∂torusVolume d
  set ψ : (Fin d → ℤ) → Bool → ℝ → ℝ := fun k σ s => ∫ u, mode k σ u * Ψ s u ∂torusVolume d
  have hr : ∀ k σ, ∀ t ∈ Icc 0 T, r k σ t = r k σ 0 + ∫ s in (0)..t, -symb k * ψ k σ s := by
    intro k σ t ht
    rw [intervalIntegral.integral_const_mul]
    have := h.weak k σ t ht.1
    simp only [r, ψ]
    linarith
  have iψ : ∀ k σ, IntervalIntegrable (ψ k σ) volume 0 T := fun k σ =>
    h.intervalIntegrable_coef_Ψ k σ hT
  have hrc : ∀ k σ, ContinuousOn (r k σ) (uIcc 0 T) := by
    intro k σ
    have h1 : ContinuousOn (fun t => r k σ 0 + ∫ s in (0)..t, -symb k * ψ k σ s) (uIcc 0 T) :=
      continuousOn_const.add
        (intervalIntegral.continuousOn_primitive_interval' ((iψ k σ).const_mul _) (by simp))
    refine h1.congr fun t ht => hr k σ t ?_
    rwa [uIcc_of_le hT] at ht
  have irψ : ∀ k σ, IntervalIntegrable (fun s => r k σ s * ψ k σ s) volume 0 T := fun k σ =>
    (iψ k σ).continuousOn_mul (hrc k σ)
  have e1 : ∀ s, ∫ u, ρ s u * smooth K (Ψ s) u ∂torusVolume d =
      fejerSum d K fun k σ => r k σ s * ψ k σ s := by
    intro s
    simp only [smooth_eq_trigSum (h.int_Ψ s)]
    exact integral_mul_trigSum _ (h.int_ρ s)
  have e2 : ∫ s in (0)..T, ∫ u, ρ s u * smooth K (Ψ s) u ∂torusVolume d =
      fejerSum d K fun k σ => ∫ s in (0)..T, r k σ s * ψ k σ s := by
    simp only [e1, fejerSum]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun P _ => ?_]
    · congr 1
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [intervalIntegral.integral_finsetSum fun σ _ => irψ _ _]
    · have h1 := IntervalIntegrable.sum (Finset.univ : Finset Bool)
        (f := fun σ s => r (freq P) σ s * ψ (freq P) σ s) fun σ _ => irψ (freq P) σ
      convert h1 using 1
      funext s
      simp
  have e3 : ∀ k σ, ∫ s in (0)..T, r k σ s * ψ k σ s ≤
      1 / 2 * (r k σ 0 * r k σ 0) + if k = 0 then T * (m₀ * (b * gs * m₀)) else 0 := by
    intro k σ
    split_ifs with hk
    · have h1 : ∫ s in (0)..T, r k σ s * ψ k σ s ≤ ∫ _s in (0)..T, m₀ * (b * gs * m₀) := by
        refine intervalIntegral.integral_mono_on hT (irψ k σ) (by simp) fun s hs => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (h.abs_coef_ρ_le k σ hs.1) (h.abs_coef_Ψ_le k σ hs.1) (abs_nonneg _) hm₀
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      nlinarith [mul_self_nonneg (r k σ 0)]
    · have h1 := mul_sub_mul_eq_integral hT (hr k σ) (hr k σ) ((iψ k σ).const_mul _)
        ((iψ k σ).const_mul _)
      have h2 : ∫ s in (0)..T, (-symb k * ψ k σ s * r k σ s + r k σ s * (-symb k * ψ k σ s)) =
          -(2 * symb k) * ∫ s in (0)..T, r k σ s * ψ k σ s := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ => by ring
      rw [h2] at h1
      have h3 := one_le_symb hk
      rw [add_zero]
      by_contra hcon
      push Not at hcon
      nlinarith [mul_self_nonneg (r k σ T), mul_self_nonneg (r k σ 0)]
  rw [e2]
  refine (fejerSum_mono e3).trans ?_
  rw [fejerSum_add, fejerSum_const_mul, fejerSum_ite_eq_zero hK]
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _
  have h1 := integral_mul_trigSum (K := K) (fun k σ => ∫ w, mode k σ w * ρ 0 w ∂torusVolume d)
    (h.int_ρ 0)
  simp only [← smooth_eq_trigSum (h.int_ρ 0)] at h1
  rw [← h1]
  have h2 : ∫ u, ρ 0 u * smooth K (ρ 0) u ∂torusVolume d ≤ ∫ u, M * ρ 0 u ∂torusVolume d := by
    refine integral_mono (integrable_mul_continuous (h.int_ρ 0) (continuous_smooth K (h.int_ρ 0)))
      ((h.int_ρ 0).const_mul M) fun u => ?_
    simp only
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (smooth_le_of_ae hK (h.int_ρ 0) hM u) (h.ρ_nonneg 0 u)
  rwa [integral_const_mul] at h2

/-- The smoothing of a jointly measurable `f`, integrable at each time, is jointly measurable. -/
theorem meas_smooth {f : ℝ → Torus d → ℝ} (hf : Measurable fun z : ℝ × Torus d => f z.1 z.2)
    (hfi : ∀ s, Integrable (f s) (torusVolume d)) (K : ℕ) :
    Measurable fun z : ℝ × Torus d => smooth K (f z.1) z.2 := by
  have h1 : (fun z : ℝ × Torus d => smooth K (f z.1) z.2) = fun z =>
      trigSum K (fun k σ => ∫ w, mode k σ w * f z.1 w ∂torusVolume d) z.2 :=
    funext fun z => smooth_eq_trigSum (hfi z.1) z.2
  rw [h1]
  unfold trigSum
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun P _ =>
    Finset.measurable_fun_sum _ fun σ _ => ?_)
  have hm0 := measurable_integral (f := fun s w => mode (freq P) σ w * f s w)
    (meas_mode_mul hf (freq P) σ)
  have hm : Measurable fun z : ℝ × Torus d => ∫ w, mode (freq P) σ w * f z.1 w ∂torusVolume d :=
    hm0.comp measurable_fst
  exact ((mode (freq P) σ).continuous.measurable.comp measurable_snd).mul hm

/-- A priori bound: the fugacity is square integrable in space and time on `(0, T]`. -/
theorem integrable_sq_Ψ (h : LimitSol d a b gs g0 ρ Ψ) (hb : 0 ≤ b * gs) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun z : ℝ × Torus d => Ψ z.1 z.2 ^ 2)
      ((volume.restrict (Ioc 0 T)).prod (torusVolume d)) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_integral_pair_le hb hT
  have hmeas : ∀ K : ℕ, Measurable fun s => ∫ u, ρ s u * smooth K (Ψ s) u ∂torusVolume d :=
    fun K => measurable_integral (h.measρ.mul (meas_smooth h.measΨ h.int_Ψ K))
  have hnn : ∀ (K : ℕ) s, 0 ≤ ∫ u, ρ s u * smooth K (Ψ s) u ∂torusVolume d := fun K s =>
    integral_nonneg fun u => mul_nonneg (h.ρ_nonneg s u) (smooth_nonneg K (h.Ψ_nonneg s) u)
  -- convergence at each time
  have hlim : ∀ s, Tendsto (fun K : ℕ => ∫ u, ρ s u * smooth K (Ψ s) u ∂torusVolume d) atTop
      (𝓝 (∫ u, ρ s u * Ψ s u ∂torusVolume d)) := by
    intro s
    obtain ⟨M, hM⟩ := h.bdd s
    obtain ⟨M', hM'⟩ := h.bddΨ hb s
    have iρΨ : Integrable (fun u => ρ s u * Ψ s u) (torusVolume d) :=
      (h.int_ρ s).mul_bdd (c := M') (h.meas_Ψ s).aestronglyMeasurable (hM'.mono fun u hu => by
        rwa [Real.norm_eq_abs, abs_of_nonneg (h.Ψ_nonneg s u)])
    have hM0 : 0 ≤ M := by
      obtain ⟨u, hu⟩ := hM.exists
      exact (h.ρ_nonneg s u).trans hu
    have h1 := (tendsto_integral_abs_smooth_sub (h.int_Ψ s)).const_mul M
    rw [mul_zero] at h1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun K => ?_) h1
    have i1 := integrable_mul_continuous (h.int_ρ s) (continuous_smooth K (h.int_Ψ s))
    have i2 : Integrable (fun u => |smooth K (Ψ s) u - Ψ s u|) (torusVolume d) :=
      ((integrable_of_continuous (continuous_smooth K (h.int_Ψ s))).sub (h.int_Ψ s)).abs
    rw [← integral_sub i1 iρΨ, Real.norm_eq_abs, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae (i1.sub iρΨ).abs
      (i2.const_mul M) (hM.mono fun u hu => ?_))
    simp only
    rw [← mul_sub, abs_mul, abs_of_nonneg (h.ρ_nonneg s u)]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  -- Fatou
  have hF : ∫⁻ s in Ioc 0 T, ENNReal.ofReal (∫ u, ρ s u * Ψ s u ∂torusVolume d) ≤
      ENNReal.ofReal C := by
    have h1 : ∀ s, ENNReal.ofReal (∫ u, ρ s u * Ψ s u ∂torusVolume d) =
        liminf (fun K : ℕ => ENNReal.ofReal (∫ u, ρ s u * smooth K (Ψ s) u ∂torusVolume d))
          atTop := fun s =>
      ((ENNReal.continuous_ofReal.tendsto _).comp (hlim s)).liminf_eq.symm
    simp only [h1]
    refine (lintegral_liminf_le fun K => (hmeas K).ennreal_ofReal).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [eventually_gt_atTop 0] with K hK
    have h2 : IntegrableOn (fun s => ∫ u, ρ s u * smooth K (Ψ s) u ∂torusVolume d) (Ioc 0 T) := by
      obtain ⟨i, _⟩ : ∃ i : ℕ, True := ⟨0, trivial⟩
      have h3 : ∀ s, ∫ u, ρ s u * smooth K (Ψ s) u ∂torusVolume d = fejerSum d K fun k σ =>
          (∫ u, mode k σ u * ρ s u ∂torusVolume d) * ∫ u, mode k σ u * Ψ s u ∂torusVolume d := by
        intro s
        simp only [smooth_eq_trigSum (h.int_Ψ s)]
        exact integral_mul_trigSum _ (h.int_ρ s)
      set m₀ := ∫ u, ρ 0 u ∂torusVolume d
      refine Measure.integrableOn_of_bounded (M := fejerSum d K fun _ _ => m₀ * (b * gs * m₀))
        (by simp)
        (hmeas K).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2
          (Eventually.of_forall fun s hs => ?_))
      rw [Real.norm_eq_abs, h3]
      refine (abs_fejerSum_le _).trans (fejerSum_mono fun k σ => ?_)
      rw [abs_mul]
      exact mul_le_mul (h.abs_coef_ρ_le k σ hs.1.le) (h.abs_coef_Ψ_le k σ hs.1.le) (abs_nonneg _)
        h.mass_nonneg'
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun s => hnn K s),
      ← intervalIntegral.integral_of_le hT]
    exact ENNReal.ofReal_le_ofReal (hC K hK)
  have hmΨ2 : Measurable fun z : ℝ × Torus d => Ψ z.1 z.2 ^ 2 := h.measΨ.pow_const 2
  refine ⟨hmΨ2.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg _),
    lintegral_prod _ hmΨ2.ennreal_ofReal.aemeasurable]
  refine lt_of_le_of_lt (b := ENNReal.ofReal (b * gs) * ENNReal.ofReal C) ?_ (by finiteness)
  refine le_trans ?_ (mul_le_mul_right hF (ENNReal.ofReal (b * gs)))
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun s => ?_
  obtain ⟨M', hM'⟩ := h.bddΨ hb s
  have iρΨ : Integrable (fun u => ρ s u * Ψ s u) (torusVolume d) :=
    (h.int_ρ s).mul_bdd (c := M') (h.meas_Ψ s).aestronglyMeasurable (hM'.mono fun u hu => by
      rwa [Real.norm_eq_abs, abs_of_nonneg (h.Ψ_nonneg s u)])
  simp only
  rw [← ENNReal.ofReal_mul hb, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (iρΨ.const_mul _) (Eventually.of_forall fun u =>
      mul_nonneg hb (mul_nonneg (h.ρ_nonneg s u) (h.Ψ_nonneg s u)))]
  refine lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_right (h.Ψ_le s u) (h.Ψ_nonneg s u)
  nlinarith

end LimitSol

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
