/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PhyslibExt.EarthScience.DirichletPointEvaluation

/-! # Tests for `EarthScience.WeakH10.norm_sq_eval_le_dirichlet_energy_add_lpNorm_sq`

Tests the bound on concrete elements of `EarthScience.WeakH10`:
1. The quadratic profile `x(1 - x)` (real part) and `2x(1 - x)` (imaginary part) at `c = 1/2`
   and multiple values of `ε > 0`, including checking that `‖u (1/2)‖² = 5/16 > 0`.
2. The zero element (equality holds trivially).
3. Counterexample without boundary conditions: when neither endpoint is required to vanish, the
   constant `1` violates the inequality at `ε = 2` (`1 > 2 * 0 + (1/2) * 1 = 1/2`).
-/

open MeasureTheory Set EarthScience

private noncomputable def quadWeakH10 : WeakH10 where
  toFun x := x * (1 - x)
  weakDeriv x := 1 - 2 * x
  weakDeriv_memLp := by
    have hcont : ContinuousOn (fun x : ℝ => 1 - 2 * x) (Icc (0 : ℝ) 1) := by fun_prop
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact MemLp.of_bound (hcont.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hC))
  toFun_eq_integral x _ := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * t) t := fun t _ => by
      have h := (hasDerivAt_id t).fun_mul ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t))
      exact h.congr_deriv (by simp only [id]; ring)
    have hint : IntervalIntegrable (fun t : ℝ => 1 - 2 * t) volume 0 x :=
      (by fun_prop : Continuous fun t : ℝ => 1 - 2 * t).intervalIntegrable 0 x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    linarith
  integral_weakDeriv_eq_zero := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * t) t := fun t _ => by
      have h := (hasDerivAt_id t).fun_mul ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t))
      exact h.congr_deriv (by simp only [id]; ring)
    have hint : IntervalIntegrable (fun t : ℝ => 1 - 2 * t) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ => 1 - 2 * t).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num

private noncomputable def scaleWeakH10 (k : ℝ) (v : WeakH10) : WeakH10 where
  toFun x := k * v.toFun x
  weakDeriv x := k * v.weakDeriv x
  weakDeriv_memLp := v.weakDeriv_memLp.const_mul k
  toFun_eq_integral x hx := by
    rw [intervalIntegral.integral_const_mul, ← v.toFun_eq_integral x hx]
  integral_weakDeriv_eq_zero := by
    rw [intervalIntegral.integral_const_mul, v.integral_weakDeriv_eq_zero, mul_zero]

-- Positive test 1: nonzero complex profile `(x(1-x), 2x(1-x))` at `c = 1/2`, `ε = 1/10`.
example :
    let μ := volume.restrict (Icc (0 : ℝ) 1)
    let v := quadWeakH10
    let w := scaleWeakH10 2 quadWeakH10
    let u : ℝ → ℂ := fun x => ⟨v.toFun x, w.toFun x⟩
    let du : ℝ → ℂ := fun x => ⟨v.weakDeriv x, w.weakDeriv x⟩
    let hdu : MemLp du 2 μ := memLp_re_im_iff.mp ⟨v.weakDeriv_memLp, w.weakDeriv_memLp⟩
    let u' : Lp ℂ 2 μ := hdu.toLp du
    ‖u (1 / 2)‖ ^ 2 = 5 / 16 ∧
      ‖u (1 / 2)‖ ^ 2 ≤
        (1 / 10 : ℝ) * ‖u'‖ ^ 2 + (1 / 10 : ℝ)⁻¹ * lpNorm u 2 μ ^ 2 := by
  refine ⟨?_, WeakH10.norm_sq_eval_le_dirichlet_energy_add_lpNorm_sq
    (by norm_num) (by norm_num) quadWeakH10 (scaleWeakH10 2 quadWeakH10)⟩
  rw [Complex.sq_norm, Complex.normSq_mk]
  change ((1 / 2 : ℝ) * (1 - 1 / 2)) * ((1 / 2 : ℝ) * (1 - 1 / 2)) +
      (2 * ((1 / 2 : ℝ) * (1 - 1 / 2))) * (2 * ((1 / 2 : ℝ) * (1 - 1 / 2))) = 5 / 16
  norm_num

-- Positive test 2: small `ε = 1/100` for the same nonzero profile.
example :
    let μ := volume.restrict (Icc (0 : ℝ) 1)
    let v := quadWeakH10
    let w := scaleWeakH10 2 quadWeakH10
    let u : ℝ → ℂ := fun x => ⟨v.toFun x, w.toFun x⟩
    let du : ℝ → ℂ := fun x => ⟨v.weakDeriv x, w.weakDeriv x⟩
    let hdu : MemLp du 2 μ := memLp_re_im_iff.mp ⟨v.weakDeriv_memLp, w.weakDeriv_memLp⟩
    let u' : Lp ℂ 2 μ := hdu.toLp du
    ‖u (1 / 2)‖ ^ 2 ≤
      (1 / 100 : ℝ) * ‖u'‖ ^ 2 + (1 / 100 : ℝ)⁻¹ * lpNorm u 2 μ ^ 2 :=
  WeakH10.norm_sq_eval_le_dirichlet_energy_add_lpNorm_sq
    (by norm_num) (by norm_num) quadWeakH10 (scaleWeakH10 2 quadWeakH10)

-- Positive test 3: zero function satisfies the bound for every `c ∈ (0, 1)` and `ε > 0`.
example {c ε : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    let z : WeakH10 := ⟨0, 0, MemLp.zero, fun _ _ => by simp, by simp⟩
    let μ := volume.restrict (Icc (0 : ℝ) 1)
    let u : ℝ → ℂ := fun x => ⟨z.toFun x, z.toFun x⟩
    let du : ℝ → ℂ := fun x => ⟨z.weakDeriv x, z.weakDeriv x⟩
    let hdu : MemLp du 2 μ := memLp_re_im_iff.mp ⟨z.weakDeriv_memLp, z.weakDeriv_memLp⟩
    let u' : Lp ℂ 2 μ := hdu.toLp du
    ‖u c‖ ^ 2 ≤ ε * ‖u'‖ ^ 2 + ε⁻¹ * lpNorm u 2 μ ^ 2 :=
  WeakH10.norm_sq_eval_le_dirichlet_energy_add_lpNorm_sq hc hε _ _

-- Counterexample without boundary conditions: constant `u = 1` violates the bound at `ε = 2`.
example :
    let μ := volume.restrict (Icc (0 : ℝ) 1)
    let u : ℝ → ℂ := fun _ => 1
    let du : ℝ → ℂ := fun _ => 0
    let hdu : MemLp du 2 μ := MemLp.zero
    let u' : Lp ℂ 2 μ := hdu.toLp du
    ¬ (‖u (1 / 2)‖ ^ 2 ≤ (2 : ℝ) * ‖u'‖ ^ 2 + (2 : ℝ)⁻¹ * lpNorm u 2 μ ^ 2) := by
  intro μ u du hdu u'
  have hu'0 : ‖u'‖ = 0 := by
    rw [Lp.norm_def, eLpNorm_congr_ae hdu.coeFn_toLp]
    simp [du]
  have hu1 : lpNorm u 2 μ = 1 := by
    have hμ_ne : μ ≠ 0 := by
      intro h0
      have := congrArg (fun m => m Set.univ) h0
      simp [μ, Real.volume_Icc] at this
    change (eLpNorm (fun _ : ℝ => (1 : ℂ)) 2 μ).toReal = 1
    rw [eLpNorm_const (1 : ℂ) (by norm_num) hμ_ne]
    simp [μ, Real.volume_Icc]
  rw [hu'0, hu1]
  norm_num [u]
