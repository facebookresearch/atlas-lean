/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Poincaré inequality in `L¹` on a disc

For a function `h` of class `C¹` on an open disc of radius `r` in the plane there is a constant
`a` with `∫ |h - a| ≤ 8 r ∫ ‖Dh‖`, both integrals over the disc
(`Complex.exists_setLIntegral_eNorm_sub_le`). The proof integrates
`|h (x + v) - h x| ≤ ∫₀¹ ‖Dh (x + t v)‖ ‖v‖ dt` over all pairs of points `x`, `x + v` of the disc,
and takes for `a` the value of `h` at a point where the integral over `v` is at most its mean.
-/

public section

open Set Metric MeasureTheory
open scoped ContDiff ENNReal

namespace Complex

/-- **Poincaré inequality on a disc.** Let `h : ℂ → ℝ` be continuously differentiable on the open
disc `B` with centre `c` and radius `r`. Then there is a real number `a` such that
`∫_B |h - a| ≤ 8 r ∫_B ‖Dh‖`, where `Dh` is the real derivative of `h`. The integrals are those of
nonnegative functions with values in `[0, ∞]`, so the right-hand side may be infinite. -/
theorem exists_setLIntegral_eNorm_sub_le {h : ℂ → ℝ} {c : ℂ} {r : ℝ}
    (hh : ContDiffOn ℝ 1 h (ball c r)) :
    ∃ a : ℝ, ∫⁻ z in ball c r, ‖h z - a‖ₑ ≤
      ENNReal.ofReal (8 * r) * ∫⁻ z in ball c r, ‖fderiv ℝ h z‖ₑ := by
  classical
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨0, by simp [ball_eq_empty.mpr hr]⟩
  set B := ball c r with hB
  have hBm : MeasurableSet B := isOpen_ball.measurableSet
  set ε := ∫⁻ z in B, ‖fderiv ℝ h z‖ₑ with hε
  set g : ℂ → ℝ≥0∞ := B.indicator fun z ↦ ‖fderiv ℝ h z‖ₑ with hg
  have hgm : Measurable g := (measurable_fderiv ℝ h).eNorm.indicator hBm
  have hgε : ∫⁻ z, g z = ε := lintegral_indicator hBm _
  set k : ℂ → ℝ := B.piecewise h 0 with hk
  have hkm : Measurable k := hh.continuousOn.measurable_piecewise continuousOn_const hBm
  have hkh : ∀ z ∈ B, k z = h z := fun z hz ↦ B.piecewise_eq_of_mem _ _ hz
  -- pointwise estimate along a segment
  have hseg : ∀ x ∈ B, ∀ v, x + v ∈ B →
      ‖k (x + v) - k x‖ₑ ≤ ‖v‖ₑ * ∫⁻ t in Icc (0 : ℝ) 1, g (x + (t : ℂ) * v) := by
    intro x hx v hxv
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + (t : ℂ) * v ∈ B := by
      intro t ht
      have := (convex_ball c r).add_smul_sub_mem hx hxv ht
      simpa only [add_sub_cancel_left, real_smul] using this
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ h (x + (t : ℂ) * v))
        (fderiv ℝ h (x + (t : ℂ) * v) v) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have h1 : HasFDerivAt h (fderiv ℝ h (x + (t : ℂ) * v)) (x + (t : ℂ) * v) :=
        ((hh.contDiffAt (isOpen_ball.mem_nhds (hmem t ht))).differentiableAt
          one_ne_zero).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ ↦ x + (t : ℂ) * v) v t := by
        simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add x
      exact h1.comp_hasDerivAt t h2
    have hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ h (x + (t : ℂ) * v) v) (uIcc 0 1) := by
      refine ContinuousOn.clm_apply ?_ continuousOn_const
      refine (hh.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp (by fun_prop) ?_
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact hmem t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have e0 : h (x + v) - h x = ∫ t in (0 : ℝ)..1, fderiv ℝ h (x + (t : ℂ) * v) v := by
      rw [hftc]; simp
    rw [hkh _ hxv, hkh _ hx, e0, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ eNorm_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
    rw [hg, indicator_of_mem (hmem t ht)]
    exact ((fderiv ℝ h (x + (t : ℂ) * v)).le_opENorm v).trans_eq (mul_comm _ _)
  -- the double integral, in the variables `x` and `v`
  set G : ℂ → ℂ → ℝ≥0∞ := fun x v ↦
    B.indicator (fun _ ↦ B.indicator (fun _ ↦ ‖k (x + v) - k x‖ₑ) (x + v)) x with hG
  have hG1 : ∀ x v, x ∈ B → x + v ∈ B → G x v = ‖k (x + v) - k x‖ₑ := fun x v hx hxv ↦ by
    simp only [hG, indicator_of_mem hx, indicator_of_mem hxv]
  have hG0 : ∀ x v, (x ∈ B → x + v ∉ B) → G x v = 0 := fun x v h ↦ by
    by_cases hx : x ∈ B
    · simp only [hG, indicator_of_mem hx, indicator_of_notMem (h hx)]
    · simp only [hG, indicator_of_notMem hx]
  have hGm : Measurable (Function.uncurry G) := by
    have h1 : Measurable fun p : ℂ × ℂ ↦ ‖k (p.1 + p.2) - k p.1‖ₑ :=
      ((hkm.comp (measurable_fst.add measurable_snd)).sub (hkm.comp measurable_fst)).eNorm
    have h2 : Function.uncurry G = (Prod.fst ⁻¹' B ∩ (fun p : ℂ × ℂ ↦ p.1 + p.2) ⁻¹' B).indicator
        fun p ↦ ‖k (p.1 + p.2) - k p.1‖ₑ := by
      ext ⟨x, v⟩
      by_cases hx : x ∈ B <;> by_cases hxv : x + v ∈ B <;> simp [hG, hx, hxv]
    rw [h2]
    exact h1.indicator ((measurable_fst hBm).inter ((measurable_fst.add measurable_snd) hBm))
  have hslice : ∀ v, ∫⁻ x, G x v ≤ (ball (0 : ℂ) (2 * r)).indicator
      (fun _ ↦ ENNReal.ofReal (2 * r) * ε) v := by
    intro v
    by_cases hv : v ∈ ball (0 : ℂ) (2 * r)
    · rw [indicator_of_mem hv]
      have hvn : ‖v‖ₑ ≤ ENNReal.ofReal (2 * r) := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (by simpa using (mem_ball_zero_iff.mp hv).le)
      calc ∫⁻ x, G x v ≤ ∫⁻ x, ‖v‖ₑ * ∫⁻ t in Icc (0 : ℝ) 1, g (x + (t : ℂ) * v) := by
            refine lintegral_mono fun x ↦ ?_
            by_cases hx : x ∈ B ∧ x + v ∈ B
            · exact (hG1 x v hx.1 hx.2).trans_le (hseg x hx.1 v hx.2)
            · exact (hG0 x v fun h h' ↦ hx ⟨h, h'⟩).trans_le zero_le
        _ = ‖v‖ₑ * ∫⁻ x, ∫⁻ t in Icc (0 : ℝ) 1, g (x + (t : ℂ) * v) :=
            lintegral_const_mul' _ _ eNorm_ne_top
        _ = ‖v‖ₑ * ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ x, g (x + (t : ℂ) * v) := by
            rw [lintegral_lintegral_swap]
            exact (hgm.comp (by fun_prop)).aemeasurable
        _ = ‖v‖ₑ * ε := by
            simp_rw [lintegral_add_right_eq_self g, hgε]
            simp
        _ ≤ _ := by gcongr
    · have h0 : ∀ x, G x v = 0 := fun x ↦ hG0 x v fun hx hxv ↦ hv (by
        rw [hB, mem_ball, dist_eq_norm] at hx hxv
        rw [mem_ball_zero_iff]
        calc ‖v‖ = ‖(x + v - c) - (x - c)‖ := by congr 1; ring
          _ ≤ ‖x + v - c‖ + ‖x - c‖ := norm_sub_le _ _
          _ < 2 * r := by linarith)
      simp only [h0, lintegral_zero, zero_le]
  have hdouble : ∫⁻ x in B, ∫⁻ y in B, ‖k y - k x‖ₑ ≤
      ENNReal.ofReal (2 * r) * ε * volume (ball (0 : ℂ) (2 * r)) := by
    calc ∫⁻ x in B, ∫⁻ y in B, ‖k y - k x‖ₑ = ∫⁻ x, ∫⁻ v, G x v := by
          rw [← lintegral_indicator hBm]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ B
          · rw [indicator_of_mem hx, ← lintegral_indicator hBm, ← lintegral_add_left_eq_self _ x]
            refine lintegral_congr fun v ↦ ?_
            by_cases hxv : x + v ∈ B
            · rw [indicator_of_mem hxv, hG1 x v hx hxv]
            · rw [indicator_of_notMem hxv, hG0 x v fun _ ↦ hxv]
          · rw [indicator_of_notMem hx]
            simp only [hG0 x _ fun h ↦ absurd h hx, lintegral_zero]
      _ = ∫⁻ v, ∫⁻ x, G x v := lintegral_lintegral_swap hGm.aemeasurable
      _ ≤ ∫⁻ v, (ball (0 : ℂ) (2 * r)).indicator (fun _ ↦ ENNReal.ofReal (2 * r) * ε) v :=
          lintegral_mono hslice
      _ = _ := by rw [lintegral_indicator isOpen_ball.measurableSet, setLIntegral_const]
  -- choose a good point
  have hB0 : volume B ≠ 0 := (measure_ball_pos _ _ hr).ne'
  have hBt : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hinner : Measurable fun x ↦ ∫⁻ y in B, ‖k y - k x‖ₑ := by
    refine Measurable.lintegral_prod_right' (f := fun p : ℂ × ℂ ↦ ‖k p.2 - k p.1‖ₑ) ?_
    exact ((hkm.comp measurable_snd).sub (hkm.comp measurable_fst)).eNorm
  obtain ⟨x, hx, hxle⟩ := exists_le_setLAverage hB0 hBt hinner.aemeasurable
  refine ⟨h x, ?_⟩
  have e1 : ∫⁻ z in B, ‖h z - h x‖ₑ = ∫⁻ z in B, ‖k z - k x‖ₑ :=
    setLIntegral_congr_fun hBm fun z hz ↦ by simp only [hkh z hz, hkh x hx]
  rw [e1]
  refine hxle.trans ?_
  rw [setLAverage_eq, ENNReal.div_le_iff hB0 hBt]
  refine hdouble.trans (le_of_eq ?_)
  have hvol : volume (ball (0 : ℂ) (2 * r)) = 4 * volume B := by
    rw [volume_ball, hB, volume_ball, ENNReal.ofReal_mul (by norm_num), mul_pow,
      ENNReal.ofReal_ofNat]
    norm_num [mul_assoc]
  rw [hvol, show (8 : ℝ) * r = 4 * (2 * r) by ring, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ENNReal.ofReal_ofNat]
  ring

end Complex
