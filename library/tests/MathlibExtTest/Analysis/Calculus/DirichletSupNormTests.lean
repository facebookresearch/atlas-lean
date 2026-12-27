/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Calculus.DirichletSupNorm

/-! # Tests for `dirichlet_sup_norm_and_relative_bound_zero`

Exercises both parts of the theorem on concrete functions and potentials:
1. The first Dirichlet eigenfunction `f(x) = sin(π x)` (nonzero, `f(0) = f(1) = 0`,
   `f'(0) = π ≠ 0`), verifying the sup-norm inequality for `ε = 1/10`.
2. Relative boundedness for the constant potential `q = 2` at `δ = 1/4`.
3. Sharpness of the Dirichlet boundary condition `f(0) = f(1) = 0` via constant `f = 1`
   at `ε = 2` (`(sup |f|)² = 1 > 1/4 = (2/2) * 0 + (1/4) * 1`).
-/

open MeasureTheory Set
open WantedExt.Analysis.Calculus.DirichletSupNormWanted

private lemma sin_pi_dirichlet :
    let μ := volume.restrict (Ioo (0 : ℝ) 1)
    let f : ℝ → ℂ := fun x => Complex.sin (Real.pi * x)
    let f' : ℝ → ℂ := fun x => Real.pi * Complex.cos (Real.pi * x)
    let f'' : ℝ → ℂ := fun x => -(Real.pi ^ 2 : ℂ) * Complex.sin (Real.pi * x)
    AbsolutelyContinuousOnInterval f 0 1 ∧ AbsolutelyContinuousOnInterval f' 0 1 ∧
      (∀ᵐ x ∂μ, HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x) ∧
      MemLp f'' 2 μ ∧ f 0 = 0 ∧ f 1 = 0 := by
  intro μ f f' f''
  have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x := fun x => by
    have hlin : HasDerivAt (fun t : ℝ => (Real.pi : ℂ) * (t : ℂ)) (Real.pi : ℂ) x := by
      simpa using (hasDerivAt_id (x : ℝ)).ofReal_comp.const_mul (Real.pi : ℂ)
    constructor
    · have h := (Complex.hasDerivAt_sin ((Real.pi : ℂ) * x)).comp x hlin
      exact h.congr_deriv (by dsimp only [f']; ring)
    · have h := ((Complex.hasDerivAt_cos ((Real.pi : ℂ) * x)).comp x hlin).const_mul
        (Real.pi : ℂ)
      exact h.congr_deriv (by dsimp only [f'']; ring)
  have hf_lip : LipschitzOnWith ‖(Real.pi : ℂ)‖₊ f (uIcc (0 : ℝ) 1) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (convex_uIcc 0 1) (fun x _ => (hderiv x).1.hasDerivWithinAt) (fun x _ => ?_)
    have hnorm : ‖Complex.cos ((Real.pi : ℂ) * x)‖ ≤ 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    have : ‖f' x‖ ≤ ‖(Real.pi : ℂ)‖ := by
      dsimp only [f']
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_left hnorm (norm_nonneg (Real.pi : ℂ))
    exact_mod_cast this
  have hf'_lip : LipschitzOnWith ‖(Real.pi : ℂ) ^ 2‖₊ f' (uIcc (0 : ℝ) 1) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (convex_uIcc 0 1) (fun x _ => (hderiv x).2.hasDerivWithinAt) (fun x _ => ?_)
    have hnorm : ‖Complex.sin ((Real.pi : ℂ) * x)‖ ≤ 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
    have : ‖f'' x‖ ≤ ‖(Real.pi : ℂ) ^ 2‖ := by
      dsimp only [f'']
      rw [norm_mul, norm_neg]
      exact (mul_le_mul_of_nonneg_left hnorm (norm_nonneg ((Real.pi : ℂ) ^ 2))).trans_eq
        (mul_one _)
    exact_mod_cast this
  refine ⟨hf_lip.absolutelyContinuousOnInterval, hf'_lip.absolutelyContinuousOnInterval,
    Filter.Eventually.of_forall hderiv, ?_, ?_, ?_⟩
  · have hcont : Continuous f'' := by dsimp only [f'']; fun_prop
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hC x (Ioo_subset_Icc_self hx)
  · simp [f]
  · simp [f, ← Complex.ofReal_sin]

-- Positive test 1: `sin(π x)` satisfies the sup-norm inequality for `ε = 1/10`.
example :
    let μ := volume.restrict (Ioo (0 : ℝ) 1)
    let f : ℝ → ℂ := fun x => Complex.sin (Real.pi * x)
    let f'' : ℝ → ℂ := fun x => -(Real.pi ^ 2 : ℂ) * Complex.sin (Real.pi * x)
    sSup ((fun x => ‖f x‖) '' Icc (0 : ℝ) 1) = 1 ∧
      (sSup ((fun x => ‖f x‖) '' Icc (0 : ℝ) 1)) ^ 2 ≤
        (1 / 10 : ℝ) / 2 * lpNorm f'' 2 μ ^ 2 +
          1 / (2 * (1 / 10 : ℝ)) * lpNorm f 2 μ ^ 2 := by
  have h1 := dirichlet_sup_norm_and_relative_bound_zero.1 (1 / 10) (by norm_num) _ _ _
    sin_pi_dirichlet
  refine ⟨?_, h1⟩
  have hle : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖Complex.sin ((Real.pi : ℂ) * x)‖ ≤ 1 := fun x _ => by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  have hbdd : BddAbove ((fun x : ℝ => ‖Complex.sin ((Real.pi : ℂ) * x)‖) ''
      Icc (0 : ℝ) 1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hle x hx
  have hmem : (1 : ℝ) ∈ (fun x : ℝ => ‖Complex.sin ((Real.pi : ℂ) * x)‖) ''
      Icc (0 : ℝ) 1 := by
    refine ⟨1 / 2, by norm_num, ?_⟩
    dsimp only
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring]
    simp
  exact le_antisymm
    (csSup_le ⟨1, hmem⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx))
    (le_csSup hbdd hmem)

-- Positive test 2: relative bound for the constant potential `q = 2` at `δ = 1/4`.
example :
    let μ := volume.restrict (Ioo (0 : ℝ) 1)
    ∃ b : ℝ, ∀ f f' f'' : ℝ → ℂ,
      (AbsolutelyContinuousOnInterval f 0 1 ∧ AbsolutelyContinuousOnInterval f' 0 1 ∧
        (∀ᵐ x ∂μ, HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x) ∧
        MemLp f'' 2 μ ∧ f 0 = 0 ∧ f 1 = 0) →
      MemLp ((fun _ : ℝ => (2 : ℂ)) * f) 2 μ ∧
        lpNorm ((fun _ : ℝ => (2 : ℂ)) * f) 2 μ ≤
          (1 / 4 : ℝ) * lpNorm (-f'') 2 μ + b * lpNorm f 2 μ := by
  have hq : MemLp (fun _ : ℝ => (2 : ℂ)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine MemLp.of_bound aestronglyMeasurable_const 2 ?_
    filter_upwards with _; norm_num
  obtain ⟨hmem, hbdd⟩ := dirichlet_sup_norm_and_relative_bound_zero.2 (fun _ => 2) hq
  obtain ⟨b, hb⟩ := hbdd (1 / 4) (by norm_num)
  exact ⟨b, fun f f' f'' hd => ⟨hmem f f' f'' hd, hb f f' f'' hd⟩⟩

-- Sharpness test: constant `f = 1` (violating `f 0 = f 1 = 0`) fails the bound at `ε = 2`.
example :
    let μ := volume.restrict (Ioo (0 : ℝ) 1)
    let f : ℝ → ℂ := fun _ => 1
    let f'' : ℝ → ℂ := fun _ => 0
    ¬ ((sSup ((fun x => ‖f x‖) '' Icc (0 : ℝ) 1)) ^ 2 ≤
        (2 : ℝ) / 2 * lpNorm f'' 2 μ ^ 2 + 1 / (2 * (2 : ℝ)) * lpNorm f 2 μ ^ 2) := by
  intro μ f f''
  have hsup : sSup ((fun x : ℝ => ‖f x‖) '' Icc (0 : ℝ) 1) = 1 := by
    have heq : (fun x : ℝ => ‖f x‖) '' Icc (0 : ℝ) 1 = {1} := by
      ext y; constructor
      · rintro ⟨x, _, rfl⟩; simp [f]
      · rintro rfl; exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [f]⟩
    rw [heq, csSup_singleton]
  have hf''0 : lpNorm f'' 2 μ = 0 := by simp [lpNorm, f'']
  have hf1 : lpNorm f 2 μ = 1 := by
    have hμ_ne : μ ≠ 0 := by
      intro h0
      have := congrArg (fun m => m Set.univ) h0
      simp [μ, Real.volume_Ioo] at this
    change (eLpNorm (fun _ : ℝ => (1 : ℂ)) 2 μ).toReal = 1
    rw [eLpNorm_const (1 : ℂ) (by norm_num) hμ_ne]
    simp [μ, Real.volume_Ioo]
  rw [hsup, hf''0, hf1]
  norm_num
