/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Adsorption.ReducedSpreadingPressure

/-!
# Numerical checks of reduced spreading pressure

The examples use nonnegative fugacities and positive model coefficients. The Freundlich case
`q f = 3 * √f` has a finite integral even though `q f / f` tends to `+∞` as `f → 0⁺`. It checks
integration of an empirical fit, not its suitability for ideal adsorbed solution theory (IAST).
-/

@[expose] public section

namespace Domains.Chemistry.Adsorption.ReducedSpreadingPressure

private theorem henry_at_four : reducedSpreadingPressure (fun f ↦ 3 * f) 4 = 12 := by
  rw [reducedSpreadingPressure_henry]
  norm_num

private theorem langmuir_at_exp_one_sub_one :
    reducedSpreadingPressure (fun f ↦ 2 * 1 * f / (1 + 1 * f)) (Real.exp 1 - 1) = 2 := by
  have hp : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr zero_le_one)
  rw [reducedSpreadingPressure_langmuir 2 zero_lt_one hp]
  simp

private theorem freundlich_at_nine :
    reducedSpreadingPressure (fun f ↦ 3 * f ^ (1 / 2 : ℝ)) 9 = 18 := by
  rw [reducedSpreadingPressure_freundlich 3 (n := 2) (by norm_num) (by norm_num),
    ← Real.sqrt_eq_rpow]
  have hs : Real.sqrt 9 = 3 := (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2
    (by norm_num)
  norm_num [hs]

end Domains.Chemistry.Adsorption.ReducedSpreadingPressure
