/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.PerronContour
public import MathlibExt.NumberTheory.LSeries.PartialSumFourier
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A mean square estimate by finite Perron inversion

Let `c > 1` and let `a` be a real sequence with `∑_{j=1}^n |aⱼ| ≤ n^(c-1)` for every
natural `n`. If `F(s) = LSeries a s / s` on `Re s = c`, then `t ↦ F(c + 2πit)` is the
Fourier transform of the integrable, square-integrable function equal to
`exp(-cv) ∑_{1 ≤ j ≤ exp v} aⱼ` for `v > 0` and zero elsewhere. If also `B ≥ 0` and
`‖F(s)‖ ≤ B/|Im s|` on that line for `|Im s| ≥ 1`, then for each `M ≥ 1` the inverse transform
truncated to frequencies `|t| ≤ M` recovers the weighted sum with integrated squared error
at most `2B²/M`.
-/

open MeasureTheory Set Filter Complex Polynomial
open scoped FourierTransform

namespace MetaMathlibExt.Perron

private lemma square_three {x a b c : ℝ} (h : |x| ≤ a + (b + c)) :
    x ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h'
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

private lemma mean_bound {T b c U : ℝ} {E : ℝ → ℝ} {f g : ℝ → ℂ}
    (hT : 1 ≤ T) (hb : 0 ≤ b) (hc : 0 ≤ c) (hf : MemLp f 2) (hg : MemLp g 2)
    (he : ∀ v : ℝ, 0 < v → v ≤ Real.log T → |E (Real.exp v)| ≤
      Real.exp (c * v) * ‖f v‖ + (Real.exp (b * v) * ‖g v‖ + U)) :
    (∫ u in (1 : ℝ)..T, E u ^ 2) ≤
      3 * T ^ (2 * c + 1) * (∫ v, ‖f v‖ ^ 2) +
        3 * T ^ (2 * b + 1) * (∫ v, ‖g v‖ ^ 2) + 3 * T * U ^ 2 * Real.log T := by
  have hT₀ := zero_lt_one.trans_le hT
  have hl := Real.log_nonneg hT
  have heq := integral_Icc_deriv_smul_of_deriv_nonneg (g := fun u => E u ^ 2)
    Real.continuous_exp.continuousOn (fun x _ => Real.hasDerivAt_exp x)
    (fun x _ => (Real.exp_pos x).le) hl
  rw [Real.exp_zero, Real.exp_log hT₀, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc] at heq
  rw [intervalIntegral.integral_of_le hT, ← heq]
  have hi {p : ℝ → ℂ} (hp : MemLp p 2) : Integrable (fun v => ‖p v‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  let μ := (volume : Measure ℝ).restrict (Ioc 0 (Real.log T))
  have h₁ : Integrable (fun v => 3 * T ^ (2 * c + 1) * ‖f v‖ ^ 2) μ :=
    (hi hf).integrableOn.const_mul _
  have h₂ : Integrable (fun v => 3 * T ^ (2 * b + 1) * ‖g v‖ ^ 2) μ :=
    (hi hg).integrableOn.const_mul _
  have h₃ : Integrable (fun _ => 3 * T * U ^ 2) μ := by unfold μ; exact integrable_const _
  have h₁₂ : Integrable (fun v => 3 * T ^ (2 * c + 1) * ‖f v‖ ^ 2 +
      3 * T ^ (2 * b + 1) * ‖g v‖ ^ 2) μ := h₁.add h₂
  calc
    _ ≤ ∫ v, 3 * T ^ (2 * c + 1) * ‖f v‖ ^ 2 + 3 * T ^ (2 * b + 1) * ‖g v‖ ^ 2 +
          3 * T * U ^ 2 ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun v => ?_) (h₁₂.add h₃) ?_
      · simp only [Pi.zero_apply, smul_eq_mul]
        positivity
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0)
        (b := Real.log T))] with v hv
      dsimp only [smul_eq_mul]
      have hvt : Real.exp v ≤ T := (Real.le_log_iff_exp_le hT₀).mp hv.2
      have hw (r x : ℝ) (hr : 0 ≤ r) :
          Real.exp v * (3 * (Real.exp (r * v) * x) ^ 2) ≤ 3 * T ^ (2 * r + 1) * x ^ 2 := by
        have hp : Real.exp v * Real.exp (r * v) ^ 2 ≤ T ^ (2 * r + 1) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add, Real.rpow_def_of_pos hT₀]
          apply Real.exp_le_exp.mpr
          nlinarith [hv.2]
        nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg x)]
      have hs := square_three (he v hv.1 hv.2)
      refine (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans ?_
      rw [mul_add, mul_add]
      exact add_le_add (add_le_add (hw _ _ hc) (hw _ _ hb))
        (by nlinarith [mul_le_mul_of_nonneg_right hvt (sq_nonneg U)])
    _ ≤ _ := by
      rw [integral_add h₁₂ h₃, integral_add h₁ h₂, integral_const_mul, integral_const_mul]
      dsimp only [μ]
      rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hl, smul_eq_mul,
        mul_comm (Real.log T)]
      exact add_le_add_left (add_le_add
        (mul_le_mul_of_nonneg_left (setIntegral_le_integral (hi hf)
          (Eventually.of_forall fun _ => sq_nonneg _)) (by positivity))
        (mul_le_mul_of_nonneg_left (setIntegral_le_integral (hi hg)
          (Eventually.of_forall fun _ => sq_nonneg _)) (by positivity))) _

private lemma bound_terms {b c T M A B H R L : ℝ} (hT : 1 ≤ T) (hb : 0 ≤ b) (hc : 1 ≤ c)
    (hM : M = T ^ (4 * c + 4)) (hR : R ≤ 2 * B ^ 2 / M)
    (hL : L ≤ 2 * A * Real.log (1 + M)) :
    3 * T ^ (2 * c + 1) * R + 3 * T ^ (2 * b + 1) * L + 3 * T * (H / T) ^ 2 * Real.log T ≤
      T ^ (2 * b + 1) * (6 * B ^ 2 + 3 * H ^ 2 + 6 * A * Real.log (1 + M)) := by
  have ht := zero_lt_one.trans_le hT
  have hm : T ^ (2 * c + 1) ≤ M := by
    rw [hM]
    exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  have hm₀ := (Real.rpow_pos_of_pos ht _).trans_le hm
  have hr : 3 * T ^ (2 * c + 1) * R ≤ 6 * B ^ 2 := by
    calc
      _ ≤ 3 * M * (2 * B ^ 2 / M) := by
        refine (mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 3 * T ^ (2 * c + 1))).trans ?_
        gcongr
      _ = _ := by field_simp; ring
  have he : 3 * T * (H / T) ^ 2 * Real.log T ≤ 3 * H ^ 2 := by
    calc
      _ ≤ 3 * T * (H / T) ^ 2 * T := by gcongr; exact Real.log_le_self ht.le
      _ = _ := by field_simp
  have h₁ := Real.one_le_rpow hT (by positivity : 0 ≤ 2 * b + 1)
  have ha := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 3 * T ^ (2 * b + 1))
  have h₂ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 6 * B ^ 2 + 3 * H ^ 2)
  linarith

private lemma right_error {f : ℝ → ℂ} {F : ℂ → ℂ} {c B M : ℝ}
    (hM : 1 ≤ M) (hB : 0 ≤ B) (hf : Integrable f) (hf₂ : MemLp f 2)
    (hF : ∀ t : ℝ, 𝓕 f t = F (c + (2 * Real.pi * t : ℝ) * I))
    (hr : ∀ s : ℂ, s.re = c → 1 ≤ |s.im| → ‖F s‖ ≤ B / |s.im|) :
    MemLp (fun v => f v - 𝓕⁻ (band F c M) v) 2 ∧
      (∫ v, ‖f v - 𝓕⁻ (band F c M) v‖ ^ 2) ≤ 2 * B ^ 2 / M := by
  have hcut : band F c M = (Icc (-M) M).indicator (𝓕 f) := by
    unfold band
    rw [funext hF]
  have hcont : Continuous (𝓕 f) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)]
    exact BoundedContinuousFunction.continuous _
  rw [hcut]
  constructor
  · have hi : Integrable ((Icc (-M) M).indicator (𝓕 f)) :=
      hcont.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
    have hm : MemLp ((Icc (-M) M).indicator (𝓕 f)) 2 := by
      apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
      have hsq : (fun t => ‖(Icc (-M) M).indicator (𝓕 f) t‖ ^ 2) =
          (Icc (-M) M).indicator (fun t => ‖𝓕 f t‖ ^ 2) := by
        funext t
        by_cases ht : t ∈ Icc (-M) M <;> simp [ht]
      rw [hsq]
      exact (hcont.norm.pow 2).continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
    exact hf₂.sub (Real.fourierInv_plancherel hi hm).1
  · apply Real.integral_norm_sub_fourierInv_indicator_sq_le hf hf₂ (zero_lt_one.trans_le hM)
    intro t ht
    have h : |t| ≤ |2 * Real.pi * t| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
    rw [hF]
    have h' := hr (c + (2 * Real.pi * t : ℝ) * I) (by simp) (by simpa using (hM.trans ht).trans h)
    simp only [add_im, ofReal_im, zero_add, mul_I_im, ofReal_re] at h'
    exact h'.trans (div_le_div_of_nonneg_left hB (by linarith) h)

/-- Let `0 < b < 1 < c` and let `a : ℕ → ℝ` satisfy `∑_{j=1}^n |aⱼ| ≤ n^(c-1)` for every
natural `n`. Assume `G` is complex differentiable at every point of the closed strip
`b ≤ Re s ≤ c` and `F(s) = G(s)/(s-1)^d` for all `s ≠ 1` with `d : ℕ`. On `Re s = c`,
suppose `F(s) = LSeries a s / s` at every height. Fix real `D,B ≥ 0`. For `|Im s| ≥ 1`,
assume `‖F(s)‖ ≤ D/|Im s|^(1/4)` on the entire strip and `‖F(s)‖ ≤ B/|Im s|` on `Re s = c`.

There exist a real polynomial `P` and a real `K ≥ 0` that work for all real `T ≥ 1` and
`A`. Set `M = T^(4c+4)`. If `‖F(b + 2πit)‖² ≤ A/(1+|t|)` for every real `t` with `|t| ≤ M`,
then the integral of `(∑_{1 ≤ j ≤ u} aⱼ - u P(log u))²` over `[1,T]` is at most
`T^(2b+1) (K + 6A log(1+M))`. -/
public theorem exists_mean_square_bound {b c D B : ℝ} {F G : ℂ → ℂ} {d : ℕ} {a : ℕ → ℝ}
    (hb : 0 < b) (hb₁ : b < 1) (hc : 1 < c) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (ha : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, ‖(a j : ℂ)‖ ≤ (n : ℝ) ^ (c - 1))
    (hg : ∀ s : ℂ, s.re ∈ Icc b c → DifferentiableAt ℂ G s)
    (he : ∀ s : ℂ, s ≠ 1 → F s = G s / (s - 1) ^ d)
    (hh : ∀ s : ℂ, s.re ∈ Icc b c → 1 ≤ |s.im| → ‖F s‖ ≤ D / |s.im| ^ (1 / 4 : ℝ))
    (hr : ∀ s : ℂ, s.re = c → 1 ≤ |s.im| → ‖F s‖ ≤ B / |s.im|)
    (heq : ∀ s : ℂ, s.re = c → F s = LSeries (fun n => (a n : ℂ)) s / s) :
    ∃ (P : ℝ[X]) (K : ℝ), 0 ≤ K ∧ ∀ T A : ℝ, 1 ≤ T →
      (∀ t : ℝ, |t| ≤ T ^ (4 * c + 4) →
        ‖F (b + (2 * Real.pi * t : ℝ) * I)‖ ^ 2 ≤ A / (1 + |t|)) →
      (∫ u in (1 : ℝ)..T,
        ((∑ j ∈ Finset.Icc 1 ⌊u⌋₊, a j) - u * P.eval (Real.log u)) ^ 2) ≤
          T ^ (2 * b + 1) * (K + 6 * A * Real.log (1 + T ^ (4 * c + 4))) := by
  obtain ⟨P, hp⟩ := exists_polynomial_band_error hb₁ hc hD hg he hh
  obtain ⟨f, hi, hf, hv, hft⟩ := LSeries.exists_fourier_partial_sum hc.le ha
  let H := 2 * D * |c - b|
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨P, 6 * B ^ 2 + 3 * H ^ 2, by positivity, fun T A hT hA => ?_⟩
  let M := T ^ (4 * c + 4)
  have hM : 1 ≤ M := Real.one_le_rpow hT (by linarith)
  have ht := zero_lt_one.trans_le hT
  have hc₀ := zero_lt_one.trans hc
  have hcont : Continuous fun t : ℝ => F (b + (2 * Real.pi * t : ℝ) * I) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    let z : ℂ := b + (2 * Real.pi * t : ℝ) * I
    have hz : z.re = b := by simp [z]
    have hz₁ : z ≠ 1 := fun e => hb₁.ne (by rw [← hz, e, one_re])
    have hd : ContinuousAt F z := by
      have hreg := (hg z (by rw [hz]; exact ⟨le_rfl, (hb₁.trans hc).le⟩)).continuousAt
      have hdiv : ContinuousAt (fun s => G s / (s - 1) ^ d) z :=
        hreg.div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.mpr hz₁))
      exact hdiv.congr (by filter_upwards [compl_singleton_mem_nhds hz₁] with s hs using
        (he s hs).symm)
    exact hd.comp (f := fun t : ℝ => (b : ℂ) + (2 * Real.pi * t : ℝ) * I) (by fun_prop)
  obtain ⟨hL, hL'⟩ := integral_norm_fourierInv_band_sq_le (zero_le_one.trans hM) hcont hA
  obtain ⟨hR, hR'⟩ := right_error hM hB hi hf (fun t => (hft t).trans
    (heq _ (by simp)).symm) hr
  refine (mean_bound (E := fun u => (∑ j ∈ Finset.Icc 1 ⌊u⌋₊, a j) - u * P.eval (Real.log u))
    (U := H / T) hT hb.le hc₀.le hR hL ?_).trans (bound_terms hT hb.le hc.le rfl hR' hL')
  intro v hv₀ hvt
  rw [Real.log_exp]
  have hsum : (∑ j ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, a j) = Real.exp (c * v) * (f v).re := by
    rw [hv v, ite_eq_left hv₀, re_ofReal_mul, ← mul_assoc, ← Real.exp_add]
    simp [neg_mul, re_sum]
  rw [hsum]
  refine (abs_sub_le _ (Real.exp (c * v) * (𝓕⁻ (band F c M) v).re) _).trans
    (add_le_add ?_ ((hp M v hM hv₀.le).trans (add_le_add le_rfl ?_)))
  · rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), ← sub_re]
    exact mul_le_mul_of_nonneg_left (abs_re_le_norm _) (Real.exp_pos _).le
  · change H * Real.exp (c * v) / (T ^ (4 * c + 4)) ^ (1 / 4 : ℝ) ≤ H / T
    rw [← Real.rpow_mul ht.le, show (4 * c + 4) * (1 / 4 : ℝ) = c + 1 by ring,
      Real.rpow_add_one ht.ne']
    have hcv : Real.exp (c * v) ≤ T ^ c := by
      rw [Real.rpow_def_of_pos ht, mul_comm c]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hvt hc₀.le)
    calc
      _ ≤ H * T ^ c / (T ^ c * T) := by gcongr
      _ = H / T := by field_simp

end MetaMathlibExt.Perron
