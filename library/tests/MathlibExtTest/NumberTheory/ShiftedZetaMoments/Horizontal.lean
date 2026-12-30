/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.Horizontal
import Mathlib.Tactic.NormNum

/-! # Comparing consecutive vertical lines -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments Complex

example {v H : ℝ} {Z : Finset ℂ} (h : LocalZeros v H Z) :
    inverseSquares Z (2 + v * I) ≤ inverseSquares Z (1 + v * I) := by
  simpa using h.inverseSquares_le (x := 1) (y := 2) (by norm_num) (by norm_num)

example {v H : ℝ} {Z : Finset ℂ} (h : LocalZeros v H Z) (rh : RiemannHypothesis)
    (hv : 0 < v) (hn : riemannZeta (1 / 2 + v * I) ≠ 0) :
    Real.log ‖riemannZeta (1 / 2 + v * I)‖ ≤
      Real.log ‖riemannZeta (1 + v * I)‖ + H * (1 - 1 / 2) := by
  simpa using h.from_critical (x := 1) rh hv hn (by norm_num) (by norm_num)

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
