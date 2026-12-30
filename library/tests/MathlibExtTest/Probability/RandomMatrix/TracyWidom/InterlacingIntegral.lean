/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomMatrix.TracyWidom.InterlacingIntegral

/-! # Tests for the integrals over interlacing configurations -/

open MeasureTheory MathlibExt.Probability.TracyWidom

-- Membership in the interlacing region: strict inequalities on both sides.
example : (![(3 / 2 : ℝ)] : Fin 1 → ℝ) ∈ interlaceBelow ![2, 1] := by
  intro i
  fin_cases i
  norm_num

example : (![(2 : ℝ)] : Fin 1 → ℝ) ∉ interlaceBelow ![2, 1] := by
  intro h
  have := (h 0).2
  norm_num at this

-- The integral does not depend on the interlaced points.
example {p : ℕ} {l m : Fin (p + 1) → ℝ} (hl : StrictAnti l) (hm : StrictAnti m) :
    ∫⁻ x in interlaceBelow l, ENNReal.ofReal (|vdm x| / √(∏ i, ∏ j, |l j - x i|))
      = ∫⁻ x in interlaceBelow m, ENNReal.ofReal (|vdm x| / √(∏ i, ∏ j, |m j - x i|)) := by
  rw [lintegral_interlaceBelow hl, lintegral_interlaceBelow hm]

-- With no point to integrate the constant is one.
example : dixonConst 0 = 1 := by
  simp [dixonConst, Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ)]
