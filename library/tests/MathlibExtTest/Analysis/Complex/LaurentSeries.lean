/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import MathlibExt.Analysis.Complex.LaurentSeries

open MathlibExt.Analysis.Complex.LaurentSeriesWanted

-- A pole at the center is allowed. The same coefficients work on two distinct circles.
example : ∃ a : ℤ → ℂ, HasSum (fun n : ℤ ↦ a n * (-1 : ℂ) ^ n) (-1) ∧
    HasSum (fun n : ℤ ↦ a n * (2 : ℂ) ^ n) (2 : ℂ)⁻¹ := by
  have hf : DifferentiableOn ℂ (fun z : ℂ ↦ (z - 1)⁻¹)
      {z : ℂ | 0 < ‖z - 1‖ ∧ ‖z - 1‖ < 3} :=
    (differentiableOn_id.sub_const 1).fun_inv fun _ hz ↦ norm_pos_iff.mp hz.1
  obtain ⟨a, ha⟩ := laurentExpansion hf
  refine ⟨a, ?_, ?_⟩
  · simpa using ha 0 (by norm_num)
  · have h : (3 : ℂ) - 1 = 2 := by norm_num
    simpa [h] using ha 3 (by norm_num [h])

-- When the center belongs to the domain, evaluation there recovers the constant coefficient.
example : ∃ a : ℤ → ℂ, a 0 = 3 ∧ ∀ z : ℂ, ‖z‖ < 1 →
    HasSum (fun n : ℤ ↦ a n * z ^ n) (z + 3) := by
  obtain ⟨a, ha⟩ := laurentExpansion (c := 0) (r := -1) (R := 1)
    (f := fun z ↦ z + 3) (differentiableOn_id.add_const 3)
  have hcenter : HasSum (fun n : ℤ ↦ a n * (0 : ℂ) ^ n) (a 0) := by
    simpa using hasSum_single (f := fun n : ℤ ↦ a n * (0 : ℂ) ^ n) 0
      (fun n hn ↦ by simp [zero_zpow _ hn])
  refine ⟨a, hcenter.unique (by simpa using ha 0 (by norm_num)), fun z hz ↦ ?_⟩
  simpa using ha z ⟨by simpa using (neg_one_lt_zero.trans_le (norm_nonneg z)), by simpa using hz⟩

-- The constructive API can be consumed without reopening the implementation.
example {f : ℂ → ℂ} {c z : ℂ} {r R s t : ℝ}
    (hf : DifferentiableOn ℂ f {w : ℂ | r < ‖w - c‖ ∧ ‖w - c‖ < R})
    (hs : s ∈ Set.Ioo (max r 0) R) (ht : t ∈ Set.Ioo (max r 0) R)
    (hz : z ∈ {w : ℂ | r < ‖w - c‖ ∧ ‖w - c‖ < R}) :
    (∀ n : ℤ, laurentCoeff f c s n = laurentCoeff f c t n) ∧
      HasSum (fun n : ℤ ↦ laurentCoeff f c s n * (z - c) ^ n) (f z) :=
  ⟨laurentCoeff_eq hf hs ht, hasSum_laurentCoeff hf hs hz⟩

-- The principal part `(z - c)⁻¹` has precisely one nonzero Laurent coefficient.
example (c : ℂ) {s : ℝ} (hs : 0 < s) (n : ℤ) :
    laurentCoeff (fun z ↦ (z - c)⁻¹) c s n = if n = -1 then 1 else 0 := by
  rw [laurentCoeff_eq_circleIntegral _ c hs.ne']
  have hIntegral :
      (∮ z in C(c, s), (z - c)⁻¹ * (z - c) ^ (-n) * (z - c)⁻¹) =
        ∮ z in C(c, s), (z - c) ^ (-n - 2 : ℤ) := by
    apply circleIntegral.integral_congr hs.le
    intro z hz
    have hzc : z - c ≠ 0 := by
      intro h
      have he : z = c := sub_eq_zero.mp h
      have hd := Metric.mem_sphere.mp hz
      rw [he, dist_self] at hd
      exact hs.ne' hd.symm
    change (z - c)⁻¹ * (z - c) ^ (-n) * (z - c)⁻¹ = (z - c) ^ (-n - 2 : ℤ)
    simp only [← zpow_neg_one, ← zpow_add₀ hzc]
    congr 1
    omega
  rw [hIntegral]
  by_cases h : n = -1
  · subst n
    have hc : c ∈ Metric.ball c s := Metric.mem_ball_self hs
    have hexp : -(-1 : ℤ) - 2 = -1 := by decide
    simp only [hexp, zpow_neg_one]
    rw [circleIntegral.integral_sub_inv_of_mem_ball hc]
    change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I) = 1
    have htwo : (2 : ℂ) ≠ 0 := by norm_num
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero htwo hpi) Complex.I_ne_zero)
  · have hn : -n - 2 ≠ (-1 : ℤ) := by omega
    simp [circleIntegral.integral_sub_zpow_of_ne hn c c, h]
