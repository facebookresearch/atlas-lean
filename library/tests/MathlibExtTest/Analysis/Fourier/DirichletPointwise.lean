/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.DirichletPointwise
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false

open Filter Topology Set MathlibExt.Analysis.FourierConvergenceWanted.Analysis

/-- A continuously differentiable function has bounded variation on `[-π, π]`. -/
private lemma boundedVariationOn_of_contDiff {f : ℝ → ℂ} (hC1 : ContDiff ℝ 1 f) :
    BoundedVariationOn f (Icc (-Real.pi) Real.pi) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
    (hC1.continuous_deriv_one.continuousOn)
  have hL : LipschitzOnWith (Real.toNNReal C) f (Icc (-Real.pi) Real.pi) :=
    (convex_Icc _ _).lipschitzOnWith_of_nnNorm_deriv_le
      (fun t _ ↦ (hC1.differentiable_one t)) fun t ht ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
        exact (hC t ht).trans (le_max_left _ _)
  have h := hL.locallyBoundedVariationOn (-Real.pi) Real.pi
    ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
  rwa [inter_self] at h

-- The classical `C¹` statement (lean-eval `fourier_dirichlet_fejer`) is a special case.
example {f : ℝ → ℂ} (hperiod : Function.Periodic f (2 * Real.pi)) (hC1 : ContDiff ℝ 1 f)
    (x : ℝ) : Tendsto (fun N : ℕ => fourierPartialSum f N x) atTop (𝓝 (f x)) :=
  dirichlet_pointwise hperiod hC1.continuous (boundedVariationOn_of_contDiff hC1) x

-- The real point 0 lies at the excluded endpoint of the circle lift's representative interval.
example (c : ℂ) :
    Tendsto (fun N : ℕ => fourierPartialSum (fun _ => c) N 0) atTop (𝓝 c) :=
  dirichlet_pointwise (_hperiod := fun _ => rfl) (hcont := continuous_const)
    (hbv := boundedVariationOn_of_contDiff contDiff_const) 0

-- The negative-frequency character converges at a point below the representative interval.
example :
    Tendsto
      (fun N : ℕ => fourierPartialSum (fun x => Complex.exp (-(x : ℂ) * Complex.I))
        N (-2 * Real.pi)) atTop (𝓝 1) := by
  have hperiod :
      Function.Periodic (fun x : ℝ => Complex.exp (-(x : ℂ) * Complex.I)) (2 * Real.pi) := by
    intro x
    push_cast
    simp only [neg_add, add_mul, Complex.exp_add, neg_mul, Complex.exp_neg,
      Complex.exp_two_pi_mul_I, inv_one, mul_one]
  have hOfReal : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hC1 : ContDiff ℝ 1 (fun x : ℝ => Complex.exp (-(x : ℂ) * Complex.I)) :=
    (hOfReal.neg.mul (contDiff_const (c := Complex.I))).cexp
  simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul, neg_neg,
    Complex.exp_two_pi_mul_I] using
    dirichlet_pointwise hperiod hC1.continuous (boundedVariationOn_of_contDiff hC1) (-2 * Real.pi)

#print axioms MathlibExt.Analysis.FourierConvergenceWanted.Analysis.dirichlet_pointwise
