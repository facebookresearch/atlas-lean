/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseen.VanBeek.CdfLimit
public import MathlibExt.Probability.BerryEsseen.VanBeek.GaussianPeriod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smoothing by a finite Fourier sum

For a real probability law and the standard Gaussian, compare the
expectations of the same upper interpolant, keeping the modulus of
each complex coefficient. Only the Gaussian law incurs an approximation
error. With a fixed cutoff `T > 0` the period grows linearly in the
order `N`. A Fourier error bound `B + C/N` for all `N > 0` then gives a
limiting inequality at every point. Reflection handles the other sign.
-/

@[expose] public noncomputable section

namespace BerryEsseen.VanBeek

open MeasureTheory ProbabilityTheory Filter
open scoped Real ComplexConjugate Topology

/-- The absolute difference between the characteristic function
of `μ` and that of the standard normal law at frequency `t`. -/
def charError (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ‖charFun μ t - charFun (gaussianReal 0 1) t‖

/-- The sum of the characteristic function errors at `Tk/N` for
`1 ≤ k < N`, weighted by twice the coefficient moduli. -/
def fourierError (μ : Measure ℝ) (T : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 N, 2 * ‖coeff N k‖ * charError μ (T * (k / (N : ℝ)))

private theorem reflected_error (μ : Measure ℝ) (T : ℝ) (N : ℕ) :
    fourierError (μ.map (fun z => -z)) T N = fourierError μ T N := by
  have hr (ν : Measure ℝ) (t : ℝ) :
      charFun (ν.map (fun z => -z)) t = conj (charFun ν t) := by
    simpa only [neg_one_mul, charFun_neg] using charFun_map_mul (μ := ν) (-1) t
  have hg (t : ℝ) : charFun (gaussianReal 0 1) t =
      conj (charFun (gaussianReal 0 1) t) := by
    simpa only [gaussianReal_map_neg, neg_zero] using hr (gaussianReal 0 1) t
  have he (t : ℝ) : charError (μ.map (fun z => -z)) t = charError μ t := by
    unfold charError
    rw [hr, hg t, ← map_sub, Complex.norm_conj, ← hg]
  simp only [fourierError, he]

private theorem integral_mode (μ : Measure ℝ) (x T : ℝ) (N k : ℕ) :
    (∫ z, phase (k * ((z - x) / (2 * π * N / T))) ∂μ) =
      phase (k * (-x / (2 * π * N / T))) * charFun μ (T * (k / (N : ℝ))) := by
  rw [charFun_apply_real, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [sub_eq_neg_add, add_div, mul_add, phase_add]
  congr 1
  rw [phase_eq]
  congr 1
  push_cast
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem upper_diff_le (x T : ℝ) (N : ℕ) :
    (∫ z, upper N ((z - x) / (2 * π * N / T)) ∂μ) -
    (∫ z, upper N ((z - x) / (2 * π * N / T)) ∂gaussianReal 0 1) ≤
      fourierError μ T N := by
  have hm : Measurable (fun z : ℝ => (z - x) / (2 * π * N / T)) := by fun_prop
  rw [integral_upper μ N hm, integral_upper (gaussianReal 0 1) N hm,
    probReal_univ, probReal_univ, add_sub_add_left_eq_sub, ← mul_sub, ← Complex.sub_re,
    ← Finset.sum_sub_distrib, Complex.re_sum, Finset.mul_sum, fourierError]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_mode, integral_mode, ← mul_sub, ← mul_sub, mul_assoc (2 : ℝ) ‖coeff N k‖]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Complex.re_le_norm _).trans_eq ?_
  rw [norm_mul, norm_mul, norm_phase, one_mul, charError]

private theorem saw_diff_le {T : ℝ} (hT : 0 < T) (x : ℝ) {N : ℕ} (hN : 0 < N) :
    (∫ z, saw ((z - x) / (2 * π * N / T)) ∂μ) -
    (∫ z, saw ((z - x) / (2 * π * N / T)) ∂gaussianReal 0 1) ≤
      fourierError μ T N + ((√(2 * π))⁻¹ * (π / T) + 1 / N) := by
  have hm : Measurable (fun z : ℝ => (z - x) / (2 * π * N / T)) := by fun_prop
  have hh : 0 < 2 * π * N / T := by positivity
  have ha := integral_mono (μ := μ) (integrable_saw hm) (integrable_upper N hm)
    (fun _ => saw_le_upper hN _)
  have hb := gaussian_error hN hh x
  rw [integral_sub (integrable_upper N hm) (integrable_saw hm),
    show 2 * π * N / T / (2 * N) = π / T by field_simp] at hb
  linarith only [ha, hb, upper_diff_le (μ := μ) x T N]

private theorem cdf_diff_le {T B C : ℝ} (hT : 0 < T)
    (h : ∀ N : ℕ, 0 < N → fourierError μ T N ≤ B + C / N) (x : ℝ) :
    cdf μ x - cdf (gaussianReal 0 1) x ≤ B + (√(2 * π))⁻¹ * (π / T) := by
  have hh : Tendsto (fun N : ℕ => 2 * π * N / T) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * π)).atTop_div_const hT
  have hc (a : ℝ) : Tendsto (fun N : ℕ => a / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := (tendsto_saw_integral μ hh x).sub (tendsto_saw_integral (gaussianReal 0 1) hh x)
  rw [sub_sub_sub_cancel_right] at hl
  have hr := ((tendsto_const_nhds (x := B)).add (hc C)).add
    ((tendsto_const_nhds (x := (√(2 * π))⁻¹ * (π / T))).add (hc 1))
  rw [add_zero, add_zero] at hr
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (saw_diff_le hT x hN).trans (add_le_add_left (h N hN) _)

/-- Let `μ` be any real probability law and `T > 0`. If the finite
Fourier error at each positive order `N` is at most `B + C/N`, the
absolute discrepancy between its cdf and the standard Gaussian cdf
at every point is at most `B + π/(T√(2π))`. -/
theorem smoothing {T B C : ℝ} (hT : 0 < T)
    (h : ∀ N : ℕ, 0 < N → fourierError μ T N ≤ B + C / N) (x : ℝ) :
    |cdf μ x - cdf (gaussianReal 0 1) x| ≤ B + (√(2 * π))⁻¹ * (π / T) := by
  rw [abs_sub_le_iff]
  refine ⟨cdf_diff_le hT h x, (reflect_cdf_le μ x).trans ?_⟩
  apply cdf_diff_le (C := C) hT
  intro N hn
  rw [reflected_error]
  exact h N hn

end BerryEsseen.VanBeek
