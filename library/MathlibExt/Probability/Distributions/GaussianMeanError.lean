/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-! # Gaussian averaging error

A uniform second-derivative bound controls the error of Gaussian averaging, including
for unbounded functions and zero variance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProbabilityTheory

private theorem linearization_error {w : ℝ → ℝ} (hw : Differentiable ℝ w)
    (hd : Differentiable ℝ (deriv w)) {M : ℝ} (hM : ∀ t, |deriv (deriv w) t| ≤ M)
    (y x : ℝ) : |w x - (w y + deriv w y * (x - y))| ≤ M * (x - y) ^ 2 := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  let r t := w t - (w y + deriv w y * (t - y))
  have dr t : HasDerivAt r (deriv w t - deriv w y) t := by
    simpa only [r, Pi.sub_def, Pi.add_def, id_eq, mul_one, zero_add, sub_zero] using
      ((hw t).hasDerivAt.sub ((hasDerivAt_const t (w y)).add
        (((hasDerivAt_id t).sub_const y).const_mul (deriv w y))))
  have hl t : |deriv w t - deriv w y| ≤ M * |t - y| :=
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => hd s) (fun s _ => hM s) (Set.mem_univ y) (Set.mem_univ t)
  have ht (t : ℝ) (h : t ∈ Set.uIcc y x) : |t - y| ≤ |x - y| := by
    rcases le_total y x with hxy | hxy
    · rw [Set.uIcc_of_le hxy] at h
      rw [abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonneg (sub_nonneg.mpr hxy)]
      linarith [h.2]
    · rw [Set.uIcc_of_ge hxy] at h
      rw [abs_of_nonpos (sub_nonpos.mpr h.2), abs_of_nonpos (sub_nonpos.mpr hxy)]
      linarith [h.1]
  have h := (convex_uIcc (𝕜 := ℝ) y x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (dr t).hasDerivWithinAt) (fun t h => (hl t).trans (by
      exact mul_le_mul_of_nonneg_left (ht t h) hM₀)) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [r, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] using h

/-- Gaussian averaging changes a twice differentiable real function by at most `M` times the
variance, uniformly in its center. Both `w` and its derivative are differentiable on the
whole line and the absolute second derivative is everywhere at most `M`. No bound on `w`
itself or on its first derivative is required. Integrability is part of the conclusion.

Hypotheses:
- The function `w : ℝ → ℝ` is differentiable everywhere.
- Its derivative is differentiable everywhere.
- There is a common bound `|w′′(t)| ≤ M` for every `t`.

Sources: Schlägel and Lewis, *Robustness of movement models*, Appendix B, equations (40)–(42);
the bound with the non-sharp constant `M` follows from two mean-value estimates.
https://doi.org/10.1007/s00285-016-1005-5. -/
theorem gaussianReal_integrable_mean_error {w : ℝ → ℝ} (hw : Differentiable ℝ w)
    (hd : Differentiable ℝ (deriv w)) {M : ℝ} (hM : ∀ t, |deriv (deriv w) t| ≤ M)
    (y : ℝ) (v : ℝ≥0) : Integrable w (gaussianReal y v) ∧
      |(∫ z, w z ∂gaussianReal y v) - w y| ≤ M * v := by
  let μ := gaussianReal y v
  let l (z : ℝ) := w y + deriv w y * (z - y)
  have hi : Integrable (fun z : ℝ => z) μ := (memLp_id_gaussianReal 1).integrable (by norm_num)
  have hi' : Integrable (fun z : ℝ => z - y) μ := hi.sub (integrable_const y)
  have hl : Integrable l μ := (integrable_const (w y)).add (hi'.const_mul _)
  have hs : Integrable (fun z : ℝ => (z - y) ^ 2) μ :=
    ((memLp_id_gaussianReal 2).sub (memLp_const y)).integrable_sq
  have hval : ∫ z, (z - y) ^ 2 ∂μ = v := by
    have h := variance_fun_id_gaussianReal (μ := y) (v := v)
    rwa [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  have hm : ∫ z, l z ∂μ = w y := by
    simp only [l, integral_add (integrable_const _) (hi'.const_mul _), integral_const_mul,
      integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, μ,
      integral_id_gaussianReal, sub_self, mul_zero, add_zero]
  have hb : ∀ᵐ z ∂μ, ‖w z - l z‖ ≤ M * (z - y) ^ 2 :=
    .of_forall (linearization_error hw hd hM y)
  have hr := (hs.const_mul M).mono'
    ((hw.continuous.sub (by dsimp [l]; fun_prop)).aestronglyMeasurable) hb
  have hwI : Integrable w μ := by
    convert hr.add hl using 1
    ext z
    change w z = w z - l z + l z
    ring
  refine ⟨hwI, ?_⟩
  have h := norm_integral_le_of_norm_le (hs.const_mul M) hb
  simpa only [integral_sub hwI hl, hm, integral_const_mul, hval, Real.norm_eq_abs] using h

end ProbabilityTheory
