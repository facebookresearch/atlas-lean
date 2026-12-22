/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.CaputoVolterraCounterexample
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum

/-! # Boundary and normalization checks for the Caputo–Volterra estimate -/

open MetaMathlibExt Real

example {z b : ℝ} (hb : 0 < b) (hz : 0 < z) :
    volterraPotential id b z = z - b - b * log (z / b) := by
  unfold volterraPotential
  simp only [id_eq, div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hb hz]
  simp [div_eq_mul_inv]

example (a : ℝ) (x : ℝ → ℝ) : HasCaputoDerivFromAt (1 / 2) a x 0 a := by
  norm_num [HasCaputoDerivFromAt]

example (a : ℝ) : HasCaputoDerivFromAt 1 a (fun s : ℝ => 3 * s) 3 a := by
  simpa [HasCaputoDerivFromAt] using (hasDerivAt_id a).const_mul 3

example : volterraOscillatoryPath 0 = 1 ∧ volterraOscillatoryPath 1 = 3 := by
  norm_num [volterraOscillatoryPath, sin_pi_div_two]
