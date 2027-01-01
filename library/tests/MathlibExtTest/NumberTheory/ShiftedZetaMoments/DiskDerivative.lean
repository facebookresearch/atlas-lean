/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.DiskDerivative
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-! # Interior bounds for an exponential and a polynomial quotient -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments Metric

example : ‖logDeriv Complex.exp 0‖ ≤ 8 := by
  have hb : ∀ z ∈ ball (0 : ℂ) 2, ‖Complex.exp z‖ ≤ Real.exp 2 * ‖Complex.exp 0‖ := by
    intro z hz
    rw [Complex.norm_exp, Complex.exp_zero, norm_one, mul_one]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans (mem_ball_zero_iff.mp hz).le)
  have h := norm_logDeriv_le_of_growth (s := 0) (d := 1) (by norm_num) (by norm_num)
    (by norm_num) Complex.differentiable_exp.differentiableOn
    (fun z _ => Complex.exp_ne_zero z) hb (by norm_num)
  norm_num at h ⊢
  exact h

example (g : ℂ → ℂ) (hg : AnalyticOnNhd ℂ g (closedBall 0 2))
    (he : ∀ z, z - 1 = (z - 1) * g z) (s : ℂ) (hs : s ∈ closedBall 0 2) :
    ‖g s‖ ≤ 3 * ‖g 0‖ := by
  have hb (z : ℂ) (hz : z ∈ sphere 0 2) : ‖z - 1‖ ≤ 3 := by
    have h := norm_sub_le z (1 : ℂ)
    norm_num [mem_sphere_zero_iff_norm.mp hz] at h
    exact h
  have h := norm_quotient_le_of_factors (g := g) (n := fun _ => 1) (Z := {1})
    (f := fun z => z - 1) (r := 1) (by norm_num) (by norm_num) (by simp) hb
    (by simp [mem_closedBall]) hg (by simpa using he) hs
  norm_num at h ⊢
  exact h

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
