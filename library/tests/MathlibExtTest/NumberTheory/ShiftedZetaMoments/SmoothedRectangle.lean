/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.SmoothedRectangle
import Mathlib.Tactic.NormNum

/-! # The formula at the left endpoint for exponential parameter two -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments Complex ArithmeticFunction

example {H R : ℝ} {s : ℂ} {Z : Finset ℂ} (h : LocalZeros s.im H Z) (rh : RiemannHypothesis)
    (hR : 4 ≤ R) (hE : Real.exp 4 ≤ R) (hH : 0 ≤ H) (hs : s.re = 1) (hi : R < s.im)
    (hz : ∀ u : ℝ, |u - s.im| ≤ R → ∃ Y, LocalZeros u H Y)
    (hab : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ H)
    (hM : (∑' n, ‖LSeries.term (fun k => (vonMangoldt k : ℂ)) 2 n‖) ≤ H) :
    2 * (-logDeriv riemannZeta s).re + (deriv (-logDeriv riemannZeta) s).re ≤
      (smoothedSum (fun n => (vonMangoldt n : ℂ)) s 2).re + 86 * H +
      336 * H * Real.exp (-(1 / 2)) + Real.exp (-1) * inverseSquares Z s := by
  have he := h.smoothed_bound (l := 2) rh (by norm_num) hR (by norm_num; exact hE)
    hH (by norm_num [hs]) (by norm_num [hs]) hi hz hab hM
  norm_num [hs] at he ⊢
  exact he

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
