/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.FitzHughNagumoLinearization

/-! Tests for the FitzHugh–Nagumo drift split and recovery-channel noise. -/

open MathlibExt.Biology.Biophysics.FitzHughNagumo WithLp

-- A nonzero rest voltage and a displacement in both coordinates.
example (x : ℝ × ℝ) : field 1 1 1 (2 / 3) x =
    linearizedDrift 1 1 (-1) (x - (-1, 0)) + driftRemainder (-1) (x - (-1, 0)) := by
  apply field_eq_linearizedDrift_add_remainder
  norm_num [IsEquilibrium, vField, wField]

example : linearizedDrift 1 1 (-1) (2, -1) = (1, 3) := by
  norm_num [linearizedDrift, jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

example (v w ve we : ℝ) : driftRemainder ve ((v, w) - (ve, we)) =
    (-(v + 2 * ve) / 3 * (v - ve) ^ 2, 0) := by
  refine Prod.ext ?_ rfl
  simp only [driftRemainder, Prod.fst_sub]
  ring

-- Equality at the boundary, including the sign of the resting voltage.
example : ‖toLp 2 (driftRemainder (-1) (-2, 0))‖ = remainderModulus (-1) 2 * 2 := by
  rw [driftRemainder, norm_toLp_fst, Real.norm_eq_abs]
  norm_num [remainderModulus]

example (ve : ℝ) : ‖toLp 2 (driftRemainder ve 0)‖ ≤ remainderModulus ve 0 * ‖toLp 2 (0 : ℝ × ℝ)‖ :=
  norm_driftRemainder_le ve (by simp)

example : (ChannelNoise.additive 3).coeff (2, -4) = (0, 3) := rfl

example : (ChannelNoise.multiplicative 3).coeff ((2, -4) + (-1, 5)) = (0, 3) := by
  norm_num [ChannelNoise.coeff]

example (e : ℝ × ℝ) : (ChannelNoise.multiplicative 3).coeff ((2, -4) + e) -
    (ChannelNoise.multiplicative 3).coeff e = (0, -12) := by
  rw [ChannelNoise.coeff_add_sub]
  norm_num
