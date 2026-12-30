/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The right edge of a Landau contour

Only the set of frequencies near zero needs to be finite. In particular, different
factorizations can give the same frequency, even with infinitely many zero coefficients.
-/

open Complex MeasureTheory

namespace MetaMathlibExt

private lemma frequency_gap {ι : Type*} {u : ι → ℝ}
    (hu : (u '' {i | |u i| ≤ 1}).Finite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, u i ≠ 0 → δ ≤ |u i| := by
  classical
  let S := insert 1 (hu.toFinset.erase 0)
  obtain ⟨v, hv, hmin⟩ := S.exists_min_image (fun t ↦ |t|) ⟨1, by simp [S]⟩
  have hv0 : v ≠ 0 := by
    rcases Finset.mem_insert.mp hv with h | h
    · exact h ▸ one_ne_zero
    · exact (Finset.mem_erase.mp h).1
  refine ⟨|v|, abs_pos.mpr hv0, fun i hi ↦ ?_⟩
  by_cases h : |u i| ≤ 1
  · exact hmin _ (Finset.mem_insert_of_mem <| Finset.mem_erase.mpr
      ⟨hi, hu.mem_toFinset.mpr ⟨i, h, rfl⟩⟩)
  · exact (hmin 1 (by simp [S])).trans (by simpa using le_of_not_ge h)

private lemma norm_integral_frequency {δ u : ℝ} (hδ : 0 < δ) (hu : u ≠ 0 → δ ≤ |u|)
    (z : ℂ) (a b : ℝ) :
    ‖(∫ t in a..b, z * exp (u * I * t)) - (↑(b - a) : ℂ) * (if u = 0 then z else 0)‖ ≤
      2 / δ * ‖z‖ := by
  by_cases h : u = 0
  · simpa [h, real_smul] using (show 0 ≤ 2 / δ * ‖z‖ by positivity)
  have e (t : ℝ) : ‖exp (u * I * t)‖ = 1 := by simp [norm_exp]
  rw [ite_eq_right h, mul_zero, sub_zero, intervalIntegral.integral_const_mul,
    integral_exp_mul_complex (mul_ne_zero (ofReal_ne_zero.mpr h) I_ne_zero), norm_mul,
    norm_div, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, mul_comm]
  gcongr
  · exact (norm_sub_le _ _).trans (by rw [e, e]; norm_num)
  · exact hu h

/-- An absolutely convergent exponential series with real frequencies, only finitely many
of which occur in `[-1,1]`, integrates over any upward vertical segment on its line of
convergence to its zero-frequency coefficient times the height, with uniformly bounded error.
Here the integral uses the height parameter, without the factor `I`. -/
public theorem norm_integral_sub_zero_frequency_le {ι : Type*} [Countable ι]
    {f : ℝ → ℂ} {u : ι → ℝ} {w : ι → ℂ} {B : ℝ}
    (hu : (u '' {i | |u i| ≤ 1}).Finite)
    (hf : ∀ t : ℝ, HasSum (fun i ↦ w i * exp (u i * (B + t * I))) (f t)) :
    ∃ C : ℝ, ∀ a b : ℝ, a ≤ b →
      ‖(∫ t in a..b, f t) - (↑(b - a) : ℂ) * (∑' i, if u i = 0 then w i else 0)‖ ≤ C := by
  obtain ⟨δ, hδ, hgap⟩ := frequency_gap hu
  let z (i : ι) : ℂ := w i * exp (u i * (B : ℂ))
  let g (i : ι) (t : ℝ) := z i * exp (u i * I * t)
  have hz : Summable fun i ↦ ‖z i‖ := by simpa [z] using (hf 0).summable.norm
  have hsum (t : ℝ) : HasSum (fun i ↦ g i t) (f t) := by
    apply (hf t).congr_fun
    intro i
    simp only [g, z, mul_add, exp_add, mul_assoc, mul_comm I (t : ℂ)]
  have hw : Summable fun i ↦ if u i = 0 then w i else 0 := by
    refine hz.of_norm_bounded fun i ↦ ?_
    split <;> simp_all only [z, ofReal_zero, zero_mul, exp_zero, mul_one, norm_zero,
      norm_nonneg, le_refl]
  refine ⟨2 / δ * ∑' i, ‖z i‖, fun a b hab ↦ ?_⟩
  have hi (i : ι) : IntegrableOn (g i) (Set.Ioc a b) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (show Continuous (g i) by unfold g; fun_prop).intervalIntegrable a b
  have hn (i : ι) (t : ℝ) : ‖g i t‖ = ‖z i‖ := by simp [g, norm_exp]
  have hs : Summable fun i ↦ ∫ t in Set.Ioc a b, ‖g i t‖ := by
    simp_rw [← intervalIntegral.integral_of_le hab, hn, intervalIntegral.integral_const,
      smul_eq_mul]
    exact hz.mul_left _
  have hint : HasSum (fun i ↦ ∫ t in a..b, g i t) (∫ t in a..b, f t) := by
    simp_rw [intervalIntegral.integral_of_le hab, ← (hsum _).tsum_eq]
    exact hasSum_integral_of_summable_integral_norm hi hs
  apply (hint.sub (hw.hasSum.mul_left (↑(b - a) : ℂ))).norm_le_of_bounded
    (hz.hasSum.mul_left (2 / δ))
  intro i
  have h : (if u i = 0 then w i else 0) = (if u i = 0 then z i else 0) := by
    split <;> simp_all only [z, ofReal_zero, zero_mul, exp_zero, mul_one]
  rw [h]
  exact norm_integral_frequency hδ (hgap i) (z i) a b

end MetaMathlibExt
