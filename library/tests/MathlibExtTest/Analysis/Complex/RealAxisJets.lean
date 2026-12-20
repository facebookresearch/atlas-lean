/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.RealAxisJets
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set Complex Metric
open scoped ContDiff

-- The restriction identity applies at nonzero real points and to derivatives of order above one.
example : iteratedDeriv 3 (fun t : ℝ => Complex.exp (t : ℂ)) 1 = Complex.exp 1 := by
  rw [iteratedDeriv_restrict_real_axis (f := Complex.exp) (by fun_prop)]
  simp [iteratedDeriv_succ, Complex.deriv_exp]

-- A nonzero value away from the real axis forces some real derivative at the origin to be nonzero.
example {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 2)) (hI : f I ≠ 0) :
    ∃ n, iteratedDeriv n (fun t : ℝ => f (t : ℂ)) 0 ≠ 0 := by
  by_contra! hall
  have h := eqOn_zero_of_real_axis_jet isOpen_ball (convex_ball (0 : ℂ) 2).isPreconnected
    (by norm_num) hf hall
  exact hI (h (by norm_num [mem_ball_zero_iff] : I ∈ ball (0 : ℂ) 2))

-- For multiplication by i the two real derivatives agree and are genuinely nonreal.
example : let g := fun y : ℝ => -I * (I * (I * (y : ℂ)))
    ContDiffAt ℝ ∞ g 0 ∧ deriv g 0 = I := by
  have h := smooth_axial_restrictions_eq_deriv (f := fun z : ℂ => I * z) (by fun_prop)
  refine ⟨h.2.1, h.2.2.symm.trans ?_⟩
  simpa using (ofRealCLM.hasDerivAt.const_mul I (x := (0 : ℝ))).deriv
