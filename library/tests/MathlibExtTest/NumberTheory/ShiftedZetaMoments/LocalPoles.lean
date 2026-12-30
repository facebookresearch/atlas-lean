/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.LocalPoles

/-! # With no local zeros only the regular error bound remains -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments Complex

example {s : ℂ} {H l R : ℝ} (h : LocalZeros s.im H ∅) (rh : RiemannHypothesis)
    (hl : 1 ≤ l) (hR : 4 ≤ R) (hE : Real.exp (2 * l) ≤ R) (hH : 0 ≤ H)
    (hs : 1 / 2 + 1 / l ≤ s.re) (hs' : s.re ≤ 2) (hi : R < s.im)
    (hz : ∀ u : ℝ, |u - s.im| ≤ R → ∃ Y, LocalZeros u H Y)
    (hab : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ H) :
    ‖verticalError R (fun w => -logDeriv riemannZeta (s + w) * exp (l * w))‖ ≤
      80 * H + 168 * l * H * Real.exp (-l * ((s.re - 1 / 2) / 2)) := by
  simpa [inverseSquares] using h.vertical_bound rh hl hR hE hH hs hs' hi hz hab

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
