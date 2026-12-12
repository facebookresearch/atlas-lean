/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.CauchyGreen

@[expose] public section

namespace MathlibExtTest.Analysis.Complex.CauchyGreen

open _root_.Complex MathlibExt.Analysis.Complex.HartogsWanted

noncomputable section

/-- A smooth bump on `ℂ`, equal to `1` on the closed unit disc and supported in the disc of
radius `2`. -/
def discBump : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The bump `discBump` as a complex-valued function. -/
def discBumpFun (z : ℂ) : ℂ := (discBump z : ℂ)

theorem contDiff_discBumpFun : ContDiff ℝ (⊤ : ℕ∞) discBumpFun :=
  ofRealCLM.contDiff.comp discBump.contDiff

theorem contDiff_one_discBumpFun : ContDiff ℝ 1 discBumpFun :=
  contDiff_discBumpFun.of_le (by exact_mod_cast le_top)

theorem hasCompactSupport_discBumpFun : HasCompactSupport discBumpFun :=
  discBump.hasCompactSupport.comp_left ofReal_zero

theorem discBumpFun_zero : discBumpFun 0 = 1 := by
  simp [discBumpFun,
    discBump.one_of_mem_closedBall (Metric.mem_closedBall_self discBump.rIn_pos.le)]

-- The Cauchy–Pompeiu formula at the origin for the bump `g`: `∫ (∂g/∂z̄)(z) / z dz = -π`.
example : (∫ z : ℂ, z⁻¹ * barDeriv discBumpFun z) = -(Real.pi : ℂ) := by
  rw [integral_inv_mul_barDeriv hasCompactSupport_discBumpFun contDiff_one_discBumpFun,
    discBumpFun_zero, mul_one]

-- The transform of the bump `g` is smooth and solves `∂u/∂z̄ = g`.
example : ContDiff ℝ (⊤ : ℕ∞) (cauchyGreenTransform discBumpFun) :=
  contDiff_cauchyGreenTransform hasCompactSupport_discBumpFun contDiff_discBumpFun

example (z : ℂ) : barDeriv (cauchyGreenTransform discBumpFun) z = discBumpFun z :=
  barDeriv_cauchyGreenTransform hasCompactSupport_discBumpFun contDiff_one_discBumpFun z

-- Outside the disc of radius `2`, the transform is holomorphic.
example : DifferentiableAt ℂ (cauchyGreenTransform discBumpFun) 3 := by
  refine differentiableAt_cauchyGreenTransform hasCompactSupport_discBumpFun
    contDiff_one_discBumpFun ?_
  simp only [discBumpFun, ofReal_eq_zero]
  exact discBump.zero_of_le_dist (by simp [discBump]; norm_num)

-- The Cauchy–Pompeiu formula: the bump is the transform of its Wirtinger derivative.
example : cauchyGreenTransform (barDeriv discBumpFun) = discBumpFun :=
  cauchyGreenTransform_barDeriv hasCompactSupport_discBumpFun contDiff_one_discBumpFun

-- The transform of `0` is `0`.
example : cauchyGreenTransform (fun _ => (0 : ℂ)) = fun _ => 0 := by
  funext z
  simp [cauchyGreenTransform_apply]

-- `∂u/∂z̄ = z̄` on the unit disc has a smooth solution (for instance `z̄² / 2`).
example : ∃ u : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) u ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, barDeriv u z = (starRingEnd ℂ) z :=
  exists_contDiff_barDeriv_eqOn_ball (by exact_mod_cast le_top) (by norm_num : (1 : ℝ) < 2)
    (conjCLE.contDiff.contDiffOn)

end

end MathlibExtTest.Analysis.Complex.CauchyGreen
