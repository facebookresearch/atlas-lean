/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Adsorption.FreundlichIsotherm
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Numerical checks for the Freundlich isotherm

The total expression gives `2 * K_F` at `n = 2`, `C_e = 4` for any real `K_F`; its physical
interpretation requires `0 < K_F`, `0 < n` and `0 ≤ C_e`. For `K_F = 3`, `C_e = 4`, the
linear case `n = 1` gives `12`, while at `n = 2` the log-log law gives `log 3 + log 2`.
For `K_F = 1`, `n = 2`, the secant slope and derivative are `10` and `5` at `C_e = 1/100`.
These finite values illustrate, rather than establish, the two infinite right-hand limits.
-/

@[expose] public section

namespace Domains.Chemistry.Adsorption.FreundlichIsotherm

private theorem uptake_at_four (K_F : ℝ) : freundlichUptake K_F 2 4 = 2 * K_F := by
  rw [freundlichUptake, ← Real.sqrt_eq_rpow, mul_comm]
  norm_num

private theorem henry_at_four : freundlichUptake 3 1 4 = 12 := by
  rw [freundlichUptake_one]
  norm_num

private theorem log_uptake_at_four :
    Real.log (freundlichUptake 3 2 4) = Real.log 3 + Real.log 2 := by
  rw [log_freundlichUptake 2 (by norm_num) (by norm_num),
    show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, ← mul_assoc]
  norm_num

private theorem secant_at_one_hundredth : freundlichUptake 1 2 (1 / 100) / (1 / 100) = 10 := by
  rw [freundlichUptake, ← Real.sqrt_eq_rpow]
  norm_num

private theorem derivative_at_one_hundredth : HasDerivAt (freundlichUptake 1 2) 5 (1 / 100) := by
  have h := hasDerivAt_freundlichUptake 1 2 (C_e := 1 / 100) (by norm_num)
  rw [Real.rpow_sub_one (by norm_num), ← Real.sqrt_eq_rpow] at h
  norm_num at h
  exact h

end Domains.Chemistry.Adsorption.FreundlichIsotherm
