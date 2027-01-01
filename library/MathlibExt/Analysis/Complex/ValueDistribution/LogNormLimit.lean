/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.LocalCompactness
public import MathlibExt.Analysis.Complex.ValueDistribution.PlaneMollification
public import MathlibExt.Analysis.Complex.ValueDistribution.RotationAverage

import Mathlib.Tactic.Linarith

/-!
# Limits of normalised logarithms of meromorphic functions

Let `g k` be meromorphic functions on `ℂ` and `T k > 0`. If the integrals of `|log ‖g k‖|` and the
numbers of zeros and poles of `g k` in every disc are bounded by a multiple of `T k`, then the
functions `-log ‖g k‖ / T k` converge, along every ultrafilter, to a function `w` in `L¹` on discs.
If moreover the number of zeros of `g k` in every disc is `o (T k)`, then `w` is weakly subharmonic.
-/

@[expose] public section

open MeasureTheory Metric Real Set Filter Topology MeromorphicOn
open scoped ContDiff

namespace ValueDistribution

-- There are continuous radial kernels of total mass one with support near the origin.
theorem exists_radial_kernel {ε : ℝ} (hε : 0 < ε) : ∃ κ : ℂ → ℝ, Continuous κ ∧
    HasCompactSupport κ ∧ (∀ t, 0 ≤ κ t) ∧ (∀ t, ε < ‖t‖ → κ t = 0) ∧
      (∀ s t, ‖s‖ = ‖t‖ → κ s = κ t) ∧ ∫ t, κ t = 1 := by
  let ψ : ℂ → ℝ := fun t ↦ max 0 (ε - ‖t‖)
  have hψ : Continuous ψ := by fun_prop
  have hψ0 (t : ℂ) (ht : ε < ‖t‖) : ψ t = 0 := max_eq_left (by linarith)
  have hψs : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 ε) fun t ht ↦ hψ0 t ?_
    simpa using ht
  have hpos : 0 < ∫ t, ψ t := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) hψ hψs
      (fun t ↦ le_max_left _ _) ?_
    simp [ψ, hε.not_ge]
  refine ⟨fun t ↦ (∫ t, ψ t)⁻¹ * ψ t, by fun_prop, hψs.mul_left, fun t ↦ ?_, fun t ht ↦ ?_,
    fun s t hst ↦ ?_, ?_⟩
  · exact mul_nonneg (inv_nonneg.2 hpos.le) (le_max_left _ _)
  · simp only [hψ0 t ht, mul_zero]
  · simp only [ψ, hst]
  · rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

/-- The mean of `log⁺ (‖t‖ / ‖y‖)` against the kernel `κ`. -/
noncomputable def kernelPosLog (κ : ℂ → ℝ) (y : ℂ) : ℝ := ∫ t, κ t * log⁺ (‖t‖ * ‖y‖⁻¹)

theorem posLog_mul_inv_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : log⁺ (a * b⁻¹) ≤ a * b⁻¹ :=
  (Real.posLog_le_abs _).trans (le_of_eq (abs_of_nonneg (by positivity)))

section kernel

variable {κ : ℂ → ℝ} {ε : ℝ}

theorem integrable_kernel_mul_posLog (hκ : Continuous κ) (hκs : HasCompactSupport κ) (y : ℂ) :
    Integrable fun t ↦ κ t * log⁺ (‖t‖ * ‖y‖⁻¹) := by
  have h1 : Continuous fun t : ℂ ↦ log⁺ (‖t‖ * ‖y‖⁻¹) :=
    Real.continuous_posLog.comp (by fun_prop)
  exact (hκ.mul h1).integrable_of_hasCompactSupport hκs.mul_right

theorem kernelPosLog_nonneg (hκ0 : ∀ t, 0 ≤ κ t) (y : ℂ) : 0 ≤ kernelPosLog κ y :=
  integral_nonneg fun t ↦ mul_nonneg (hκ0 t) Real.posLog_nonneg

theorem kernelPosLog_le (hκ : Continuous κ) (hκs : HasCompactSupport κ) (hκ0 : ∀ t, 0 ≤ κ t)
    (hε : ∀ t, ε < ‖t‖ → κ t = 0) (hκ1 : ∫ t, κ t = 1) (y : ℂ) :
    kernelPosLog κ y ≤ ε * ‖y‖⁻¹ := by
  have h1 : kernelPosLog κ y ≤ ∫ t, κ t * (ε * ‖y‖⁻¹) := by
    refine integral_mono (integrable_kernel_mul_posLog hκ hκs y)
      ((hκ.integrable_of_hasCompactSupport hκs).mul_const _) fun t ↦ ?_
    rcases le_or_gt ‖t‖ ε with ht | ht
    · refine mul_le_mul_of_nonneg_left ?_ (hκ0 t)
      refine (posLog_mul_inv_le (norm_nonneg t) (norm_nonneg y)).trans ?_
      gcongr
    · simp only [hε t ht, zero_mul, le_refl]
  rwa [integral_mul_const, hκ1, one_mul] at h1

-- **Jensen's formula averaged against a radial kernel**, at almost every centre.
theorem ae_kernelMean_log_norm_eq {g : ℂ → ℂ} (hg : Meromorphic g)
    (hord : ∀ z, meromorphicOrderAt g z ≠ ⊤) (hκ : Continuous κ) (hκs : HasCompactSupport κ)
    (hε : ∀ t, ε < ‖t‖ → κ t = 0) (hκr : ∀ s t, ‖s‖ = ‖t‖ → κ s = κ t) (hκ1 : ∫ t, κ t = 1) :
    ∀ᵐ c : ℂ, ∀ R, ‖c‖ + ε ≤ R → kernelMean κ (fun z ↦ Real.log ‖g z‖) c =
      Real.log ‖g c‖ + ∑ u ∈ suppBall (divisor g univ) R,
        (divisor g univ u : ℝ) * kernelPosLog κ (c - u) := by
  filter_upwards [ae_log_norm_eq_circleAverage_sub hg hord] with c hc R hR
  have hloc := locallyIntegrable_log_norm hg hord
  have hint : Integrable fun t ↦ κ t * Real.log ‖g (c + t)‖ := by
    have h1 := (integrable_kernel_sub_mul hκ hκs hloc c).comp_add_left c
    simpa only [add_sub_cancel_left] using h1
  rw [kernelMean, ← (integrable_circleAverage_norm hint).2]
  have h1 : ∀ᵐ t : ℂ, circleAverage (fun t ↦ κ t * Real.log ‖g (c + t)‖) 0 ‖t‖ =
      κ t * Real.log ‖g c‖ + ∑ u ∈ suppBall (divisor g univ) R,
        (divisor g univ u : ℝ) * (κ t * log⁺ (‖t‖ * ‖c - u‖⁻¹)) := by
    have h0 : ∀ᵐ t : ℂ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [h0] with t ht
    have h2 : circleAverage (fun s ↦ κ s * Real.log ‖g (c + s)‖) 0 ‖t‖ =
        circleAverage (fun s ↦ κ t • Real.log ‖g (s + c)‖) 0 ‖t‖ := by
      refine circleAverage_congr_sphere fun s hs ↦ ?_
      rw [abs_norm, mem_sphere_zero_iff_norm] at hs
      simp only [hκr s t hs, add_comm c s, smul_eq_mul]
    rw [h2, circleAverage_fun_smul, circleAverage_map_add_const (f := fun z ↦ Real.log ‖g z‖),
      smul_eq_mul]
    rcases le_or_gt ‖t‖ ε with htε | htε
    · have h3 := hc ‖t‖ R (norm_pos_iff.2 ht) (by linarith)
      have h4 : circleAverage (fun z ↦ Real.log ‖g z‖) c ‖t‖ = Real.log ‖g c‖ +
          ∑ u ∈ suppBall (divisor g univ) R, (divisor g univ u : ℝ) * log⁺ (‖t‖ * ‖c - u‖⁻¹) := by
        linarith
      rw [h4, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    · simp [hε t htε]
  rw [integral_congr_ae h1, integral_add ((hκ.integrable_of_hasCompactSupport hκs).mul_const _)
    (integrable_finsetSum _ fun u _ ↦ (integrable_kernel_mul_posLog hκ hκs _).const_mul _),
    integral_mul_const, hκ1, one_mul,
    integral_finsetSum _ fun u _ ↦ (integrable_kernel_mul_posLog hκ hκs _).const_mul _]
  congr 1
  exact Finset.sum_congr rfl fun u _ ↦ integral_const_mul _ _

end kernel

/-- The normalised function `-log ‖g‖ / T`. -/
noncomputable def normLog (g : ℂ → ℂ) (T : ℝ) (z : ℂ) : ℝ := -(T⁻¹ * Real.log ‖g z‖)

section normLog

variable {g : ℂ → ℂ} {T : ℝ}

theorem locallyIntegrable_normLog (hg : Meromorphic g) (hord : ∀ z, meromorphicOrderAt g z ≠ ⊤)
    (T : ℝ) : LocallyIntegrable (normLog g T) :=
  ((locallyIntegrable_log_norm hg hord).smul T⁻¹).neg

theorem measurable_normLog (hg : Meromorphic g) (T : ℝ) : Measurable (normLog g T) :=
  ((measurable_log_norm hg).const_mul T⁻¹).neg

theorem kernelMean_normLog (κ : ℂ → ℝ) (c : ℂ) :
    kernelMean κ (normLog g T) c = -(T⁻¹ * kernelMean κ (fun z ↦ Real.log ‖g z‖) c) := by
  simp only [kernelMean, normLog]
  rw [← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  ring

-- Radial means of `normLog g T` over small discs are close to `normLog g T`, in terms of the number
-- of zeros and poles of `g`.
theorem exists_setIntegral_abs_kernelMean_normLog_sub_le (R : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (g : ℂ → ℂ) (T ε : ℝ) (κ : ℂ → ℝ), Meromorphic g → (∀ z, meromorphicOrderAt g z ≠ ⊤) →
      0 < T → 0 < ε → ε ≤ 1 → Continuous κ → HasCompactSupport κ → (∀ t, 0 ≤ κ t) →
      (∀ t, ε < ‖t‖ → κ t = 0) → (∀ s t, ‖s‖ = ‖t‖ → κ s = κ t) → ∫ t, κ t = 1 →
      (∫ z in closedBall (0 : ℂ) R, |kernelMean κ (normLog g T) z - normLog g T z| ≤
        C * ε * ((∑ u ∈ suppBall (divisor g univ) (R + 1), |(divisor g univ u : ℝ)|) / T)) ∧
      ∫ z in closedBall (0 : ℂ) R, max 0 (normLog g T z - kernelMean κ (normLog g T) z) ≤
        C * ε * ((∑ u ∈ suppBall (divisor g univ) (R + 1), max 0 (divisor g univ u : ℝ)) / T) := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_setIntegral_inv_norm_sub_le R
  refine ⟨C, hC0, fun g T ε κ hg hord hT hε hε1 hκ hκs hκ0 hκε hκr hκ1 ↦ ?_⟩
  set Z := suppBall (divisor g univ) (R + 1) with hZ
  have hloc := locallyIntegrable_normLog hg hord T
  have hae : ∀ᵐ c ∂volume.restrict (closedBall (0 : ℂ) R),
      normLog g T c - kernelMean κ (normLog g T) c =
        T⁻¹ * ∑ u ∈ Z, (divisor g univ u : ℝ) * kernelPosLog κ (c - u) := by
    filter_upwards [ae_restrict_of_ae (ae_kernelMean_log_norm_eq hg hord hκ hκs hκε hκr hκ1),
      ae_restrict_mem measurableSet_closedBall] with c hc hcR
    rw [mem_closedBall_zero_iff] at hcR
    rw [kernelMean_normLog, hc (R + 1) (by linarith), normLog]
    ring
  -- a general bound
  have hgen (d : ℂ → ℝ) (hd : ∀ u, 0 ≤ d u) :
      IntegrableOn (fun c ↦ T⁻¹ * ∑ u ∈ Z, d u * (ε * ‖c - u‖⁻¹)) (closedBall 0 R) ∧
      ∫ c in closedBall (0 : ℂ) R, T⁻¹ * ∑ u ∈ Z, d u * (ε * ‖c - u‖⁻¹) ≤
        C * ε * ((∑ u ∈ Z, d u) / T) := by
    have h1 (u : ℂ) : IntegrableOn (fun c ↦ d u * (ε * ‖c - u‖⁻¹)) (closedBall 0 R) :=
      ((hC u).1.const_mul _).const_mul _
    refine ⟨(integrable_finsetSum _ fun u _ ↦ h1 u).const_mul _, ?_⟩
    rw [integral_const_mul, integral_finsetSum _ fun u _ ↦ h1 u]
    have h2 : ∑ u ∈ Z, ∫ c in closedBall (0 : ℂ) R, d u * (ε * ‖c - u‖⁻¹) ≤
        ∑ u ∈ Z, d u * (ε * C) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [integral_const_mul, integral_const_mul]
      have := (hC u).2
      have := hd u
      gcongr
    calc _ ≤ T⁻¹ * ∑ u ∈ Z, d u * (ε * C) := by gcongr
      _ = _ := by
        rw [← Finset.sum_mul]
        ring
  constructor
  · obtain ⟨h1, h2⟩ := hgen (fun u ↦ |(divisor g univ u : ℝ)|) fun u ↦ abs_nonneg _
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z ↦ abs_nonneg _) h1 ?_) h2
    filter_upwards [hae] with c hc
    rw [abs_sub_comm, hc, abs_mul, abs_of_pos (inv_pos.2 hT)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hT.le)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (kernelPosLog_nonneg hκ0 _)]
    exact mul_le_mul_of_nonneg_left (kernelPosLog_le hκ hκs hκ0 hκε hκ1 _) (abs_nonneg _)
  · obtain ⟨h1, h2⟩ := hgen (fun u ↦ max 0 (divisor g univ u : ℝ)) fun u ↦ le_max_left _ _
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z ↦ le_max_left _ _) h1 ?_)
      h2
    filter_upwards [hae] with c hc
    rw [hc]
    refine max_le ?_ ?_
    · refine mul_nonneg (inv_nonneg.2 hT.le) (Finset.sum_nonneg fun u _ ↦ ?_)
      have : (0 : ℝ) ≤ max 0 (divisor g univ u : ℝ) := le_max_left _ _
      positivity
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_) (inv_nonneg.2 hT.le)
      refine mul_le_mul (le_max_right _ _) (kernelPosLog_le hκ hκs hκ0 hκε hκ1 _)
        (kernelPosLog_nonneg hκ0 _) (le_max_left _ _)

end normLog

-- **Existence of limits.** If the integrals of `|log ‖g k‖|` and the numbers of zeros and poles of
-- `g k` in discs are bounded by multiples of `T k`, the functions `-log ‖g k‖ / T k` converge in
-- `L¹` on discs along the ultrafilter.
theorem exists_tendsto_normLog {ι : Type*} (𝓤 : Ultrafilter ι) {g : ι → ℂ → ℂ} {T : ι → ℝ}
    (hg : ∀ k, Meromorphic (g k)) (hord : ∀ k z, meromorphicOrderAt (g k) z ≠ ⊤)
    (hT : ∀ k, 0 < T k)
    (hbd : ∀ R : ℝ, ∃ C, ∀ᶠ k in 𝓤,
      ∫ z in closedBall (0 : ℂ) R, |Real.log ‖g k z‖| ≤ C * T k)
    (hdiv : ∀ R : ℝ, ∃ C, ∀ᶠ k in 𝓤,
      ∑ u ∈ suppBall (divisor (g k) univ) R, |(divisor (g k) univ u : ℝ)| ≤ C * T k) :
    ∃ w : ℂ → ℝ, Measurable w ∧ LocallyIntegrable w ∧ ∀ R : ℝ,
      Tendsto (fun k ↦ ∫ z in closedBall (0 : ℂ) R, |normLog (g k) (T k) z - w z|) 𝓤 (𝓝 0) := by
  refine exists_tendsto_setIntegral_abs_sub 𝓤
    (fun k ↦ locallyIntegrable_normLog (hg k) (hord k) (T k)) (fun R ↦ ?_) fun R _ η hη ↦ ?_
  · obtain ⟨C, hC⟩ := hbd R
    refine ⟨C, hC.mono fun k hk ↦ ?_⟩
    have h1 : ∫ z in closedBall (0 : ℂ) R, |normLog (g k) (T k) z| =
        (T k)⁻¹ * ∫ z in closedBall (0 : ℂ) R, |Real.log ‖g k z‖| := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp only [normLog, abs_neg, abs_mul, abs_of_pos (inv_pos.2 (hT k))]
    rw [h1, inv_mul_le_iff₀ (hT k), mul_comm]
    exact hk
  · obtain ⟨C₁, hC₁, h1⟩ := exists_setIntegral_abs_kernelMean_normLog_sub_le R
    obtain ⟨C, hC⟩ := hdiv (R + 1)
    set C' := max C 0 with hC'
    have hC'0 : 0 ≤ C' := le_max_right _ _
    set ε := min 1 (η / (C₁ * C' + 1)) with hε
    have hε0 : 0 < ε := lt_min one_pos (by positivity)
    obtain ⟨κ, hκ, hκs, hκ0, hκε, hκr, hκ1⟩ := exists_radial_kernel hε0
    refine ⟨κ, hκ, hκs, hC.mono fun k hk ↦ ?_⟩
    refine ((h1 (g k) (T k) ε κ (hg k) (hord k) (hT k) hε0 (min_le_left _ _) hκ hκs hκ0 hκε hκr
      hκ1).1).trans ?_
    have h2 : (∑ u ∈ suppBall (divisor (g k) univ) (R + 1), |(divisor (g k) univ u : ℝ)|) / T k ≤
        C' := by
      rw [div_le_iff₀ (hT k)]
      exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hT k).le)
    calc _ ≤ C₁ * ε * C' := by gcongr
      _ = (C₁ * C') * ε := by ring
      _ ≤ (C₁ * C') * (η / (C₁ * C' + 1)) := by
        gcongr
        exact min_le_right _ _
      _ ≤ η := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hC₁ hC'0]

-- Circle averages commute with kernel means.
theorem circleAverage_kernelMean {κ φ : ℂ → ℝ} (hκ : Continuous κ) (hκs : HasCompactSupport κ)
    (hφm : Measurable φ) (hφ : LocallyIntegrable φ) (x : ℂ) (r : ℝ) :
    Integrable (fun t ↦ κ t * circleAverage φ (x + t) r) ∧
      circleAverage (kernelMean κ φ) x r = ∫ t, κ t * circleAverage φ (x + t) r := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict_Ioc 0 (2 * π)
  let F : ℂ × ℝ → ℝ := fun q ↦ κ q.1 * φ (circleMap x r q.2 + q.1)
  have hcm : Continuous (circleMap x r) := continuous_circleMap x r
  have hFm : Measurable F := by
    have := hκ.measurable
    have := hcm.measurable
    fun_prop
  have hint {κ φ : ℂ → ℝ} (hκ : Continuous κ) (hκs : HasCompactSupport κ)
      (hφ : LocallyIntegrable φ) (c : ℂ) : Integrable fun t ↦ κ t * φ (c + t) := by
    have h1 := (integrable_kernel_sub_mul hκ hκs hφ c).comp_add_left c
    simpa only [add_sub_cancel_left] using h1
  have hFi : Integrable F (volume.prod μ) := by
    refine (integrable_prod_iff' hFm.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun α ↦ hint hκ hκs hφ (circleMap x r α), ?_⟩
    have h1 : (fun α ↦ ∫ t, ‖F (t, α)‖) =
        fun α ↦ kernelMean (fun t ↦ |κ t|) (fun z ↦ |φ z|) (circleMap x r α) := by
      ext α
      simp only [F, kernelMean, Real.norm_eq_abs, abs_mul]
    have h2 : LocallyIntegrable fun z ↦ |φ z| := by
      intro z
      obtain ⟨s, hs, hsi⟩ := hφ z
      exact ⟨s, hs, hsi.abs⟩
    rw [h1]
    exact ((continuous_kernelMean hκ.abs hκs.abs h2).comp hcm).integrableOn_Ioc
  have h1 (t : ℂ) : κ t * circleAverage φ (x + t) r = (2 * π)⁻¹ * ∫ α, F (t, α) ∂μ := by
    rw [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le h2π, ← mul_assoc,
      mul_comm (κ t), mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun α ↦ ?_)
    simp only [F, circleMap]
    congr 2
    ring
  simp only [h1]
  refine ⟨hFi.integral_prod_left.const_mul _, ?_⟩
  rw [integral_const_mul, integral_integral_swap (f := fun t α ↦ F (t, α)) hFi,
    circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le h2π]
  rfl

section limit

variable {ι : Type*} (𝓤 : Ultrafilter ι) {g : ι → ℂ → ℂ} {T : ι → ℝ}
  (hg : ∀ k, Meromorphic (g k)) (hord : ∀ k z, meromorphicOrderAt (g k) z ≠ ⊤) (hT : ∀ k, 0 < T k)
  (hzero : ∀ R : ℝ, Tendsto (fun k ↦ (∑ u ∈ suppBall (divisor (g k) univ) R,
    max 0 (divisor (g k) univ u : ℝ)) / T k) 𝓤 (𝓝 0))
  {w : ℂ → ℝ} (hw : LocallyIntegrable w)
  (hlim : ∀ R : ℝ, Tendsto (fun k ↦
    ∫ z in closedBall (0 : ℂ) R, |normLog (g k) (T k) z - w z|) 𝓤 (𝓝 0))

include hg hord hT hzero hw hlim

-- If the zeros of `g k` are negligible, the limit of `-log ‖g k‖ / T k` is almost everywhere at
-- most its mean against radial kernels.
theorem ae_le_kernelMean_of_tendsto_normLog {κ : ℂ → ℝ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hκ : Continuous κ) (hκs : HasCompactSupport κ) (hκ0 : ∀ t, 0 ≤ κ t)
    (hκε : ∀ t, ε < ‖t‖ → κ t = 0) (hκr : ∀ s t, ‖s‖ = ‖t‖ → κ s = κ t) (hκ1 : ∫ t, κ t = 1) :
    ∀ᵐ c, w c ≤ kernelMean κ w c := by
  obtain ⟨M, ρ, hM0, -, hM, -⟩ := exists_bound_of_hasCompactSupport hκ hκs
  have hW (k : ι) := locallyIntegrable_normLog (hg k) (hord k) (T k)
  have hkw := continuous_kernelMean hκ hκs hw
  have hball : ∀ n : ℕ, ∀ᵐ c ∂volume.restrict (closedBall (0 : ℂ) n), w c ≤ kernelMean κ w c := by
    intro n
    have hK := isCompact_closedBall (0 : ℂ) n
    obtain ⟨C, hC0, hC⟩ := exists_setIntegral_abs_kernelMean_normLog_sub_le n
    set V := volume.real (closedBall (0 : ℂ) n) with hV
    have hwi : IntegrableOn (fun z ↦ w z - kernelMean κ w z) (closedBall 0 n) :=
      (hw.integrableOn_isCompact hK).sub (hkw.continuousOn.integrableOn_compact hK)
    have hwi' : IntegrableOn (fun z ↦ max 0 (w z - kernelMean κ w z)) (closedBall 0 n) := by
      have h1 := hwi.pos_part
      refine h1.congr (Eventually.of_forall fun z ↦ max_comm _ _)
    have hle : ∫ z in closedBall (0 : ℂ) n, max 0 (w z - kernelMean κ w z) ≤ 0 := by
      have h1 := (((hzero (n + 1)).const_mul (C * ε)).add (hlim n)).add
        ((hlim (n + 1)).const_mul (V * M))
      simp only [mul_zero, add_zero] at h1
      refine ge_of_tendsto' h1 fun k ↦ ?_
      have hkW := continuous_kernelMean hκ hκs (hW k)
      have i1 : IntegrableOn (fun z ↦ max 0 (normLog (g k) (T k) z -
          kernelMean κ (normLog (g k) (T k)) z)) (closedBall 0 n) := by
        have h2 : IntegrableOn (fun z ↦ normLog (g k) (T k) z -
            kernelMean κ (normLog (g k) (T k)) z) (closedBall 0 n) :=
          ((hW k).integrableOn_isCompact hK).sub (hkW.continuousOn.integrableOn_compact hK)
        exact h2.pos_part.congr (Eventually.of_forall fun z ↦ max_comm _ _)
      have i2 : IntegrableOn (fun z ↦ |normLog (g k) (T k) z - w z|) (closedBall 0 n) :=
        (((hW k).integrableOn_isCompact hK).sub (hw.integrableOn_isCompact hK)).abs
      set I := ∫ y in closedBall (0 : ℂ) (n + 1), |normLog (g k) (T k) y - w y| with hI
      have i3 : IntegrableOn (fun _ : ℂ ↦ M * I) (closedBall 0 n) :=
        integrableOn_const hK.measure_lt_top.ne
      have i12 : IntegrableOn (fun z ↦ max 0 (normLog (g k) (T k) z -
          kernelMean κ (normLog (g k) (T k)) z) + |normLog (g k) (T k) z - w z|)
          (closedBall 0 n) := i1.add i2
      have h2 : ∫ z in closedBall (0 : ℂ) n, max 0 (w z - kernelMean κ w z) ≤
          ∫ z in closedBall (0 : ℂ) n, ((max 0 (normLog (g k) (T k) z -
            kernelMean κ (normLog (g k) (T k)) z) + |normLog (g k) (T k) z - w z|) + M * I) := by
        refine integral_mono_ae hwi' (i12.add i3) ?_
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
        rw [mem_closedBall_zero_iff] at hz
        have h3 := abs_le.1 (abs_kernelMean_sub_le hκ hκs (hW k) hw hM hκε (c := z)
          (R := (n : ℝ) + 1) (by linarith))
        have h4 := neg_abs_le (normLog (g k) (T k) z - w z)
        have h5 := le_max_right 0 (normLog (g k) (T k) z - kernelMean κ (normLog (g k) (T k)) z)
        have h6 := le_max_left 0 (normLog (g k) (T k) z - kernelMean κ (normLog (g k) (T k)) z)
        have h7 : 0 ≤ M * I :=
          mul_nonneg hM0 (integral_nonneg fun y ↦ abs_nonneg _)
        have h8 := abs_nonneg (normLog (g k) (T k) z - w z)
        refine max_le (by linarith) ?_
        linarith [h3.1, h3.2]
      rw [integral_add i12 i3, integral_add i1 i2, setIntegral_const, smul_eq_mul, ← hV] at h2
      have h3 := (hC (g k) (T k) ε κ (hg k) (hord k) (hT k) hε hε1 hκ hκs hκ0 hκε hκr hκ1).2
      calc _ ≤ _ := h2
        _ ≤ _ := by rw [mul_assoc V M]; gcongr
    have h1 := (integral_eq_zero_iff_of_nonneg (fun z ↦ le_max_left _ _) hwi').1
      (le_antisymm hle (integral_nonneg fun z ↦ le_max_left _ _))
    filter_upwards [h1] with z hz
    have h2 : max 0 (w z - kernelMean κ w z) = 0 := hz
    linarith [le_max_right 0 (w z - kernelMean κ w z)]
  have h1 : ∀ᵐ c : ℂ, ∀ n : ℕ, c ∈ closedBall (0 : ℂ) n → w c ≤ kernelMean κ w c :=
    ae_all_iff.2 fun n ↦ (ae_restrict_iff' measurableSet_closedBall).1 (hball n)
  filter_upwards [h1] with c hc
  obtain ⟨n, hn⟩ := exists_nat_ge ‖c‖
  exact hc n (by simpa using hn)

-- If the zeros of `g k` are negligible, the means of the limit of `-log ‖g k‖ / T k` against
-- non-negative kernels satisfy the sub-mean-value inequality.
theorem kernelMean_le_circleAverage_of_tendsto_normLog {κ : ℂ → ℝ} (hκ : Continuous κ)
    (hκs : HasCompactSupport κ) (hκ0 : ∀ t, 0 ≤ κ t) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    kernelMean κ w x ≤ circleAverage (kernelMean κ w) x r := by
  obtain ⟨M, ρ, hM0, hρ0, hM, hρ⟩ := exists_bound_of_hasCompactSupport hκ hκs
  have hW (k : ι) := locallyIntegrable_normLog (hg k) (hord k) (T k)
  have hkw := continuous_kernelMean hκ hκs hw
  obtain ⟨C, hC0, hC⟩ := exists_forall_setIntegral_inv_norm_sub_le (‖x‖ + ρ)
  set R := ‖x‖ + r + ρ with hR
  have hint (φ : ℂ → ℝ) (hφ : LocallyIntegrable φ) : Integrable fun t ↦ κ t * φ (x + t) := by
    have h1 := (integrable_kernel_sub_mul hκ hκs hφ x).comp_add_left x
    simpa only [add_sub_cancel_left] using h1
  -- the inequality for `g k`, up to a small error
  have hk (k : ι) : kernelMean κ (normLog (g k) (T k)) x ≤
      circleAverage (kernelMean κ (normLog (g k) (T k))) x r + (r * (M * C)) *
        ((∑ u ∈ suppBall (divisor (g k) univ) R, max 0 (divisor (g k) univ u : ℝ)) / T k) := by
    obtain ⟨h1, h2⟩ := circleAverage_kernelMean hκ hκs (measurable_normLog (hg k) (T k)) (hW k) x r
    set Z := suppBall (divisor (g k) univ) R with hZ
    have hinv (u : ℂ) : Integrable (fun t ↦ κ t * ‖x + t - u‖⁻¹) ∧
        ∫ t, κ t * ‖x + t - u‖⁻¹ ≤ M * C := by
      have hsupp : ∀ y, y ∉ closedBall (0 : ℂ) (‖x‖ + ρ) → κ (y - x) = 0 := by
        intro y hy
        rw [mem_closedBall_zero_iff, not_le] at hy
        refine hρ _ ?_
        have := norm_sub_norm_le y x
        linarith
      have h3 : Integrable fun y ↦ κ (y - x) * ‖y - u‖⁻¹ := by
        have h4 : IntegrableOn (fun y ↦ κ (y - x) * ‖y - u‖⁻¹) (closedBall 0 (‖x‖ + ρ)) :=
          (hC u).1.bdd_mul (c := M) (hκ.comp (continuous_sub_right x)).aestronglyMeasurable
            (Eventually.of_forall fun y ↦ hM _)
        refine h4.integrable_of_forall_notMem_eq_zero fun y hy ↦ ?_
        rw [hsupp y hy, zero_mul]
      have h5 := h3.comp_add_left x
      simp only [add_sub_cancel_left] at h5
      refine ⟨h5, ?_⟩
      have h6 := kernelMean_eq κ (fun y ↦ ‖y - u‖⁻¹) x
      rw [kernelMean] at h6
      rw [h6]
      have h7 := abs_integral_mul_le_of_support (a := fun y ↦ κ (y - x)) (hC u).1
        (fun y ↦ hM _) hsupp
      refine (le_abs_self _).trans (h7.trans (mul_le_mul_of_nonneg_left ?_ hM0))
      refine le_trans (le_of_eq ?_) (hC u).2
      exact integral_congr_ae (Eventually.of_forall fun y ↦ abs_of_nonneg (by positivity))
    have h3 : ∀ᵐ t : ℂ, κ t * normLog (g k) (T k) (x + t) ≤
        κ t * circleAverage (normLog (g k) (T k)) (x + t) r + (T k)⁻¹ *
          ∑ u ∈ Z, max 0 (divisor (g k) univ u : ℝ) * r * (κ t * ‖x + t - u‖⁻¹) := by
      have h4 := (measurePreserving_add_left volume x).quasiMeasurePreserving.ae
        (ae_log_norm_eq_circleAverage_sub (hg k) (hord k))
      filter_upwards [h4] with t ht
      rcases le_or_gt ‖t‖ ρ with htρ | htρ
      · have h5 := ht r R hr (by linarith [norm_add_le x t])
        have h6 : circleAverage (normLog (g k) (T k)) (x + t) r =
            -((T k)⁻¹ * circleAverage (fun z ↦ Real.log ‖g k z‖) (x + t) r) := by
          have h7 := circleAverage_fun_smul (a := -(T k)⁻¹) (f := fun z ↦ Real.log ‖g k z‖)
            (c := x + t) (R := r)
          simp only [smul_eq_mul] at h7
          rw [← neg_mul, ← h7]
          congr 1
          ext z
          rw [normLog, neg_mul]
        have h7 : normLog (g k) (T k) (x + t) = circleAverage (normLog (g k) (T k)) (x + t) r +
            (T k)⁻¹ * ∑ u ∈ Z, (divisor (g k) univ u : ℝ) * log⁺ (r * ‖x + t - u‖⁻¹) := by
          rw [h6, normLog, h5]
          ring
        have h8 : ∑ u ∈ Z, (divisor (g k) univ u : ℝ) * log⁺ (r * ‖x + t - u‖⁻¹) ≤
            ∑ u ∈ Z, max 0 (divisor (g k) univ u : ℝ) * (r * ‖x + t - u‖⁻¹) :=
          Finset.sum_le_sum fun u _ ↦ mul_le_mul (le_max_right _ _)
            (posLog_mul_inv_le hr.le (norm_nonneg _)) Real.posLog_nonneg (le_max_left _ _)
        have h9 : κ t * ((T k)⁻¹ * ∑ u ∈ Z, (divisor (g k) univ u : ℝ) *
            log⁺ (r * ‖x + t - u‖⁻¹)) ≤ (T k)⁻¹ * ∑ u ∈ Z,
              max 0 (divisor (g k) univ u : ℝ) * r * (κ t * ‖x + t - u‖⁻¹) := by
          calc _ ≤ κ t * ((T k)⁻¹ * ∑ u ∈ Z, max 0 (divisor (g k) univ u : ℝ) *
                (r * ‖x + t - u‖⁻¹)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8
                  (inv_nonneg.2 (hT k).le)) (hκ0 t)
            _ = _ := by
                rw [mul_left_comm, Finset.mul_sum]
                congr 1
                exact Finset.sum_congr rfl fun u _ ↦ by ring
        rw [h7, mul_add]
        linarith
      · simp [hρ t htρ]
    have i1 (u : ℂ) : Integrable fun t ↦
        max 0 (divisor (g k) univ u : ℝ) * r * (κ t * ‖x + t - u‖⁻¹) := (hinv u).1.const_mul _
    have h4 := integral_mono_ae (hint _ (hW k))
      (h1.add ((integrable_finsetSum _ fun u _ ↦ i1 u).const_mul _)) h3
    rw [h2]
    refine h4.trans ?_
    simp only [Pi.add_apply]
    rw [integral_add h1 ((integrable_finsetSum _ fun u _ ↦ i1 u).const_mul _), integral_const_mul,
      integral_finsetSum _ fun u _ ↦ i1 u]
    have h5 : ∑ u ∈ Z, ∫ t, max 0 (divisor (g k) univ u : ℝ) * r * (κ t * ‖x + t - u‖⁻¹) ≤
        ∑ u ∈ Z, max 0 (divisor (g k) univ u : ℝ) * r * (M * C) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [integral_const_mul]
      have : (0 : ℝ) ≤ max 0 (divisor (g k) univ u : ℝ) := le_max_left _ _
      exact mul_le_mul_of_nonneg_left (hinv u).2 (by positivity)
    have h6 : (T k)⁻¹ * ∑ u ∈ Z, max 0 (divisor (g k) univ u : ℝ) * r * (M * C) =
        r * (M * C) * ((∑ u ∈ Z, max 0 (divisor (g k) univ u : ℝ)) / T k) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      ring
    have h7 := mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 (hT k).le)
    linarith
  -- pass to the limit
  have hx : ∀ y : ℂ, ‖y‖ + ρ ≤ R → ∀ k, |kernelMean κ (normLog (g k) (T k)) y - kernelMean κ w y| ≤
      M * ∫ z in closedBall (0 : ℂ) R, |normLog (g k) (T k) z - w z| := fun y hy k ↦
    abs_kernelMean_sub_le hκ hκs (hW k) hw hM hρ hy
  have hlimM := (hlim R).const_mul M
  rw [mul_zero] at hlimM
  have h1 : Tendsto (fun k ↦ kernelMean κ (normLog (g k) (T k)) x) 𝓤 (𝓝 (kernelMean κ w x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun k ↦ dist_nonneg) (fun k ↦ ?_) hlimM
    rw [Real.dist_eq]
    exact hx x (by linarith) k
  have h2 : Tendsto (fun k ↦ circleAverage (kernelMean κ (normLog (g k) (T k))) x r) 𝓤
      (𝓝 (circleAverage (kernelMean κ w) x r)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun k ↦ dist_nonneg) (fun k ↦ ?_) hlimM
    have hkW := continuous_kernelMean hκ hκs (hW k)
    have c1 : CircleIntegrable (kernelMean κ (normLog (g k) (T k))) x r :=
      hkW.continuousOn.circleIntegrable hr.le
    have c2 : CircleIntegrable (kernelMean κ w) x r := hkw.continuousOn.circleIntegrable hr.le
    rw [Real.dist_eq, ← circleAverage_fun_sub c1 c2]
    refine abs_circleAverage_le_circleAverage_abs.trans ?_
    refine circleAverage_mono_on_of_le_circle (c1.sub c2).abs fun z hz ↦ ?_
    refine hx z ?_ k
    rw [abs_of_pos hr, mem_sphere, dist_eq_norm] at hz
    have := norm_sub_norm_le z x
    linarith
  have h3 := h2.add ((hzero R).const_mul (r * (M * C)))
  rw [mul_zero, add_zero] at h3
  exact le_of_tendsto_of_tendsto' h1 h3 hk

end limit

-- If the means of `w : ℂ → ℝ` against non-negative kernels satisfy the sub-mean-value inequality,
-- then `w` is weakly subharmonic as a function on `ℝ × ℝ`.
theorem isWeaklySubharmonic_of_kernelMean {w : ℂ → ℝ}
    (h : ∀ κ : ℂ → ℝ, Continuous κ → HasCompactSupport κ → (∀ t, 0 ≤ κ t) → ∀ (x : ℂ) (r : ℝ),
      0 < r → kernelMean κ w x ≤ circleAverage (kernelMean κ w) x r) :
    IsWeaklySubharmonic fun p ↦ w ⟨p.1, p.2⟩ := by
  intro κ hκ hκs hκ0 x r hr _
  let e : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  let κ' : ℂ → ℝ := fun z ↦ κ (e (-z))
  have hκ' : Continuous κ' := hκ.continuous.comp (e.continuous.comp continuous_neg)
  have hκ's : HasCompactSupport κ' := (hκs.comp_homeomorph e).comp_homeomorph (Homeomorph.neg ℂ)
  have hconv (y : ℝ × ℝ) : conv κ (fun p ↦ w ⟨p.1, p.2⟩) y = kernelMean κ' w ⟨y.1, y.2⟩ := by
    have h1 := Complex.volume_preserving_equiv_real_prod.integral_comp'
      (f := Complex.measurableEquivRealProd) (fun t : ℝ × ℝ ↦ κ t * w ⟨(y - t).1, (y - t).2⟩)
    rw [conv, ← h1, kernelMean, ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [κ']
    congr 2
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd_apply, sub_eq_add_neg]
  have h1 := h κ' hκ' hκ's (fun t ↦ hκ0 _) ⟨x.1, x.2⟩ r hr
  rw [hconv x]
  refine h1.trans (le_of_eq ?_)
  rw [circleMean, circleAverage_def, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun α _ ↦ ?_
  simp only [hconv]
  congr 1
  apply Complex.ext <;> simp [circleMap, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

end ValueDistribution
