/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.LocalRegular
import Mathlib.Tactic.NormNum

/-! # Tests of nonvanishing and the bound for simple fractions -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example (rh : RiemannHypothesis) :
    DifferentiableAt ℂ (-logDeriv riemannZeta) (3 / 4) := by
  have hn : (3 / 4 : ℂ) ≠ 1 := by norm_num
  exact neg_logDeriv_differentiableAt hn (zeta_ne_zero rh (by norm_num) hn)

example {v H : ℝ} {Z : Finset ℂ} (h : LocalZeros v H Z) : ‖principal Z 1‖ ≤ 2 * H := by
  simpa using h.norm_principal (s := 1) (l := 1) le_rfl (by norm_num)

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
