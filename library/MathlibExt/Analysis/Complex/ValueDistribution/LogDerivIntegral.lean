/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.LocalLogDeriv
public import MathlibExt.Analysis.Complex.ValueDistribution.RotationAverage

import Mathlib.Tactic.Linarith

/-!
# An area form of the lemma on the logarithmic derivative

For `g` meromorphic on `ℂ` with finite meromorphic order at every point, the integral of
`log⁺ ‖g' / g‖` over the closed disc `‖z‖ ≤ S`, `S ≥ 0`, is at most `C * (1 + log (1 + I + n))`.
Here `C` depends only on `S`, and on the disc `‖z‖ ≤ S + 2`, `I` is the integral of `|log ‖g‖|`
and `n` counts the zeros and poles of `g` with multiplicity.
-/

public section

open MeasureTheory Metric Real Set Filter Topology MeromorphicOn

namespace ValueDistribution

theorem suppBall_mono {D : Function.locallyFinsupp ℂ ℤ} {R R' : ℝ} (hR : 0 ≤ R) (h : R ≤ R') :
    suppBall D R ⊆ suppBall D R' := by
  intro u hu
  rw [mem_suppBall hR] at hu
  rw [mem_suppBall (hR.trans h)]
  exact ⟨hu.1.trans h, hu.2⟩

-- There is a circle, of radius between `S + 1` and `S + 2`, on which the average of a non-negative
-- function is controlled by its integral over the disc of radius `S + 2`.
theorem exists_circleAverage_le_setIntegral {S : ℝ} (hS : 0 ≤ S) : ∃ C, 0 ≤ C ∧
    ∀ φ : ℂ → ℝ, (∀ z, 0 ≤ φ z) → IntegrableOn φ (closedBall 0 (S + 2)) →
      ∃ R, S + 1 ≤ R ∧ R ≤ S + 2 ∧
        circleAverage φ 0 R ≤ C * ∫ z in closedBall (0 : ℂ) (S + 2), φ z := by
  set A : Set ℂ := closedBall 0 (S + 2) \ ball 0 (S + 1) with hA
  have hAm : MeasurableSet A := measurableSet_closedBall.diff measurableSet_ball
  have hAfin : volume A ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne
  have hApos : volume A ≠ 0 := by
    have h1 : ball ((S + 3 / 2 : ℝ) : ℂ) (1 / 2) ⊆ A := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      have h2 : ‖((S + 3 / 2 : ℝ) : ℂ)‖ = S + 3 / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have h3 := norm_sub_norm_le z ((S + 3 / 2 : ℝ) : ℂ)
      have h4 := norm_sub_norm_le ((S + 3 / 2 : ℝ) : ℂ) z
      rw [norm_sub_rev] at h4
      rw [h2] at h3 h4
      refine ⟨by simp only [mem_closedBall_zero_iff]; linarith, ?_⟩
      simp only [mem_ball_zero_iff, not_lt]
      linarith
    exact ((measure_ball_pos volume _ (by norm_num)).trans_le (measure_mono h1)).ne'
  refine ⟨(volume.real A)⁻¹, by positivity, fun φ hφ hint ↦ ?_⟩
  have hsub : A ⊆ closedBall 0 (S + 2) := sdiff_subset
  set Φ : ℂ → ℝ := A.indicator φ with hΦ
  have hΦi : Integrable Φ := (hint.mono_set hsub).integrable_indicator hAm
  have hΦ0 (z : ℂ) : 0 ≤ Φ z := indicator_nonneg (fun z _ ↦ hφ z) z
  obtain ⟨h1, h2⟩ := integrable_circleAverage_norm hΦi
  obtain ⟨t, htA, ht⟩ := exists_le_setAverage hApos hAfin h1.integrableOn
  have ht1 : S + 1 ≤ ‖t‖ := by
    have := htA.2
    simpa only [mem_ball_zero_iff, not_lt] using this
  have ht2 : ‖t‖ ≤ S + 2 := by simpa using htA.1
  refine ⟨‖t‖, ht1, ht2, ?_⟩
  have h3 : circleAverage φ 0 ‖t‖ = circleAverage Φ 0 ‖t‖ := by
    refine circleAverage_congr_sphere fun z hz ↦ ?_
    rw [abs_norm, mem_sphere_zero_iff_norm] at hz
    have hzA : z ∈ A := by
      refine ⟨by simpa [hz] using ht2, ?_⟩
      simpa only [mem_ball_zero_iff, not_lt, hz] using ht1
    rw [hΦ, indicator_of_mem hzA]
  have h4 : ∫ z in A, circleAverage Φ 0 ‖z‖ ≤ ∫ z in closedBall (0 : ℂ) (S + 2), φ z := by
    calc ∫ z in A, circleAverage Φ 0 ‖z‖ ≤ ∫ z : ℂ, circleAverage Φ 0 ‖z‖ :=
          setIntegral_le_integral h1 (Eventually.of_forall fun z ↦
            circleAverage_nonneg_of_nonneg fun x _ ↦ hΦ0 x)
      _ = ∫ z in A, φ z := by rw [h2, hΦ, integral_indicator hAm]
      _ ≤ _ := setIntegral_mono_set hint (Eventually.of_forall hφ) (Eventually.of_forall hsub)
  rw [h3]
  refine ht.trans ?_
  rw [setAverage_eq, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- **Area form of the lemma on the logarithmic derivative.** For `S ≥ 0` there is a constant `C`
such that, for every meromorphic function `g` on `ℂ` that vanishes identically near no point, the
integral of `log⁺ ‖g' / g‖` over the closed disc of radius `S` about `0` is at most
`C * (1 + log (1 + I + n))`, where `I` is the integral of `|log ‖g‖|` over the closed disc of radius
`S + 2` about `0` and `n` is the number of zeros and poles of `g` there, with multiplicities. -/
theorem exists_setIntegral_posLog_norm_logDeriv_le {S : ℝ} (hS : 0 ≤ S) : ∃ C, 0 ≤ C ∧
    ∀ g : ℂ → ℂ, Meromorphic g → (∀ z, meromorphicOrderAt g z ≠ ⊤) →
      IntegrableOn (fun z ↦ log⁺ ‖logDeriv g z‖) (closedBall 0 S) ∧
      ∫ z in closedBall (0 : ℂ) S, log⁺ ‖logDeriv g z‖ ≤
        C * (1 + Real.log (1 + (∫ z in closedBall (0 : ℂ) (S + 2), |Real.log ‖g z‖|) +
          ∑ u ∈ suppBall (divisor g univ) (S + 2), |(divisor g univ u : ℝ)|)) := by
  obtain ⟨C₁, hC₁, hcirc⟩ := exists_circleAverage_le_setIntegral hS
  obtain ⟨C₀, hC₀, hinv⟩ := exists_forall_setIntegral_inv_norm_sub_le S
  set V := volume.real (closedBall (0 : ℂ) S) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set L := 2 * log⁺ (2 * (S + 2)) with hL
  have hL0 : 0 ≤ L := mul_nonneg zero_le_two Real.posLog_nonneg
  set C₄ := C₀ + 2 * (S + 2) * V * (C₁ + L) with hC₄
  have hC₄0 : 0 ≤ C₄ := by positivity
  refine ⟨V + C₄, by positivity, fun g hg hord ↦ ?_⟩
  set Z := suppBall (divisor g univ) (S + 2) with hZ
  set I := ∫ z in closedBall (0 : ℂ) (S + 2), |Real.log ‖g z‖| with hI
  set n := ∑ u ∈ Z, |(divisor g univ u : ℝ)| with hn
  have hI0 : 0 ≤ I := integral_nonneg fun z ↦ abs_nonneg _
  have hn0 : 0 ≤ n := Finset.sum_nonneg fun u _ ↦ abs_nonneg _
  obtain ⟨R, hR1, hR2, hRavg⟩ := hcirc (fun z ↦ |Real.log ‖g z‖|) (fun z ↦ abs_nonneg _)
    (integrableOn_log_norm hg hord (S + 2)).abs
  have hR0 : 0 < R := by linarith
  have hball : closedBall (0 : ℂ) S ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  -- the pointwise bound
  let X : ℂ → ℝ := fun z ↦ (∑ u ∈ Z, |(divisor g univ u : ℝ)| * ‖z - u‖⁻¹) +
    2 * (S + 2) * (C₁ * I + n * L)
  have hX0 (z : ℂ) : 0 ≤ X z := by
    have : 0 ≤ ∑ u ∈ Z, |(divisor g univ u : ℝ)| * ‖z - u‖⁻¹ :=
      Finset.sum_nonneg fun u _ ↦ by positivity
    positivity
  have hZR : suppBall (divisor g univ) R ⊆ Z := suppBall_mono hR0.le hR2
  have hpt : ∀ᵐ z ∂volume.restrict (closedBall (0 : ℂ) S), ‖logDeriv g z‖ ≤ X z := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hball (ae_norm_logDeriv_le hg hord hR0)
    filter_upwards [h1, ae_restrict_mem measurableSet_closedBall] with z hz hzS
    rw [mem_closedBall_zero_iff] at hzS
    refine hz.trans (add_le_add ?_ ?_)
    · exact Finset.sum_le_sum_of_subset_of_nonneg hZR fun u _ _ ↦ by positivity
    · have h2 : 2 * R / (R - ‖z‖) ^ 2 ≤ 2 * (S + 2) := by
        have h3 : 1 ≤ (R - ‖z‖) ^ 2 := one_le_pow₀ (by linarith)
        calc 2 * R / (R - ‖z‖) ^ 2 ≤ 2 * R / 1 := by gcongr
          _ ≤ 2 * (S + 2) := by linarith
      have h3 : 2 * log⁺ (2 * R) - Real.log R ≤ L := by
        have h4 : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
        have h5 : log⁺ (2 * R) ≤ log⁺ (2 * (S + 2)) :=
          Real.posLog_le_posLog (by linarith) (by linarith)
        linarith
      have h4 : ∑ u ∈ suppBall (divisor g univ) R, |(divisor g univ u : ℝ)| ≤ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hZR fun u _ _ ↦ abs_nonneg _
      have h5 : 0 ≤ ∑ u ∈ suppBall (divisor g univ) R, |(divisor g univ u : ℝ)| :=
        Finset.sum_nonneg fun u _ ↦ abs_nonneg _
      have h6 : 0 ≤ circleAverage (fun ζ ↦ |Real.log ‖g ζ‖|) 0 R :=
        circleAverage_nonneg_of_nonneg fun x _ ↦ abs_nonneg _
      have h7 : circleAverage (fun ζ ↦ |Real.log ‖g ζ‖|) 0 R +
          (∑ u ∈ suppBall (divisor g univ) R, |(divisor g univ u : ℝ)|) *
            (2 * log⁺ (2 * R) - Real.log R) ≤ C₁ * I + n * L := by
        refine add_le_add hRavg ?_
        calc _ ≤ (∑ u ∈ suppBall (divisor g univ) R, |(divisor g univ u : ℝ)|) * L :=
              mul_le_mul_of_nonneg_left h3 h5
          _ ≤ n * L := mul_le_mul_of_nonneg_right h4 hL0
      calc _ ≤ 2 * R / (R - ‖z‖) ^ 2 * (C₁ * I + n * L) :=
            mul_le_mul_of_nonneg_left h7 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
  -- integrate
  have hXi : IntegrableOn X (closedBall 0 S) := by
    refine Integrable.add ?_ (integrableOn_const measure_closedBall_lt_top.ne)
    exact integrable_finsetSum _ fun u _ ↦ (hinv u).1.const_mul _
  have hXI : ∫ z in closedBall (0 : ℂ) S, X z ≤ C₄ * (I + n) := by
    have h1 : ∫ z in closedBall (0 : ℂ) S, X z = (∑ u ∈ Z, |(divisor g univ u : ℝ)| *
        ∫ z in closedBall (0 : ℂ) S, ‖z - u‖⁻¹) + V * (2 * (S + 2) * (C₁ * I + n * L)) := by
      simp only [X]
      rw [integral_add (integrable_finsetSum _ fun u _ ↦ (hinv u).1.const_mul _)
        (integrableOn_const measure_closedBall_lt_top.ne), setIntegral_const, smul_eq_mul,
        integral_finsetSum _ fun u _ ↦ (hinv u).1.const_mul _]
      congr 1
      exact Finset.sum_congr rfl fun u _ ↦ integral_const_mul _ _
    have h2 : ∑ u ∈ Z, |(divisor g univ u : ℝ)| * ∫ z in closedBall (0 : ℂ) S, ‖z - u‖⁻¹ ≤
        n * C₀ := by
      rw [hn, Finset.sum_mul]
      exact Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hinv u).2 (abs_nonneg _)
    rw [h1]
    calc _ ≤ n * C₀ + V * (2 * (S + 2) * (C₁ * I + n * L)) := by gcongr
      _ ≤ C₄ * (I + n) := by
        have h3 : 0 ≤ C₀ * I := by positivity
        have h4 : 0 ≤ 2 * (S + 2) * V * L * I := by positivity
        have h5 : 0 ≤ 2 * (S + 2) * V * C₁ * n := by positivity
        have h6 : C₄ * (I + n) = n * C₀ + V * (2 * (S + 2) * (C₁ * I + n * L)) +
            (C₀ * I + 2 * (S + 2) * V * L * I + 2 * (S + 2) * V * C₁ * n) := by
          rw [hC₄]
          ring
        linarith
  have ha : 0 < 1 + (I + n) := by positivity
  have hlog (z : ℂ) (hz : ‖logDeriv g z‖ ≤ X z) :
      log⁺ ‖logDeriv g z‖ ≤ Real.log (1 + (I + n)) + (1 + (I + n))⁻¹ * X z := by
    have h1 : log⁺ ‖logDeriv g z‖ ≤ Real.log (1 + X z) := by
      rw [Real.posLog_def]
      refine max_le (Real.log_nonneg (by linarith [hX0 z])) ?_
      rcases (norm_nonneg (logDeriv g z)).eq_or_lt with h2 | h2
      · simp only [← h2, Real.log_zero]
        exact Real.log_nonneg (by linarith [hX0 z])
      · exact Real.log_le_log h2 (by linarith)
    have h2 := Real.log_le_sub_one_of_pos
      (div_pos (by linarith [hX0 z] : 0 < 1 + X z) ha)
    rw [Real.log_div (by linarith [hX0 z]) ha.ne'] at h2
    have h3 : (1 + X z) / (1 + (I + n)) - 1 ≤ (1 + (I + n))⁻¹ * X z := by
      rw [div_sub_one ha.ne', div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hYi : IntegrableOn (fun z ↦ Real.log (1 + (I + n)) + (1 + (I + n))⁻¹ * X z)
      (closedBall 0 S) :=
    Integrable.add (integrableOn_const measure_closedBall_lt_top.ne) (hXi.const_mul _)
  have hmeas : Measurable fun z ↦ log⁺ ‖logDeriv g z‖ := by
    have h1 : Measurable (logDeriv g) := (measurable_deriv g).div hg.measurable
    exact Real.continuous_posLog.measurable.comp h1.norm
  have hint : IntegrableOn (fun z ↦ log⁺ ‖logDeriv g z‖) (closedBall 0 S) := by
    refine Integrable.mono' hYi hmeas.aestronglyMeasurable (hpt.mono fun z hz ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg]
    exact hlog z hz
  refine ⟨hint, ?_⟩
  have h1 : ∫ z in closedBall (0 : ℂ) S, log⁺ ‖logDeriv g z‖ ≤
      ∫ z in closedBall (0 : ℂ) S, (Real.log (1 + (I + n)) + (1 + (I + n))⁻¹ * X z) :=
    integral_mono_ae hint hYi (hpt.mono hlog)
  refine h1.trans ?_
  rw [integral_add (integrableOn_const measure_closedBall_lt_top.ne) (hXi.const_mul _),
    setIntegral_const, smul_eq_mul, integral_const_mul, add_assoc]
  have h2 : (1 + (I + n))⁻¹ * ∫ z in closedBall (0 : ℂ) S, X z ≤ C₄ := by
    calc _ ≤ (1 + (I + n))⁻¹ * (C₄ * (I + n)) := by gcongr
      _ = C₄ * ((I + n) / (1 + (I + n))) := by ring
      _ ≤ C₄ * 1 := by
        gcongr
        exact div_le_one_of_le₀ (by linarith) ha.le
      _ = C₄ := mul_one _
  have h3 : 0 ≤ Real.log (1 + (I + n)) := Real.log_nonneg (by linarith)
  calc _ ≤ V * Real.log (1 + (I + n)) + C₄ := by gcongr
    _ ≤ _ := by nlinarith

end ValueDistribution
