/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauContour

open Filter Asymptotics Complex MetaMathlibExt MetaMathlibExt.Landau

-- A bounded integral, with no resonant frequency, leaves only the error term.
example {f : ℂ → ℂ} {B E₂ E₁ τ T C x : ℝ}
    (hfin : ∀ S : Set ℂ, IsCompact S → {z ∈ S | f z = 0}.Finite) (hx : 1 < x)
    (hf : ∀ z : ℂ, τ < z.im → AnalyticAt ℂ f z)
    (hloc : ∀ z : ℂ, τ < z.im → f z = 0 → E₂ < z.re ∧ z.re < E₁)
    (hb : E₁ + 1 ≤ B) (hC : 0 < C) (h : HasLandauDiskBounds f B E₂ E₁ T C)
    (hr : ∃ M : ℝ, ∀ a b : ℝ, a ≤ b →
      ‖∫ t in a..b, (x : ℂ) ^ ((B : ℂ) + t * I) * logDeriv f (B + t * I)‖ ≤ M) :
    weightedZeroSum f E₂ E₁ x =O[atTop] Real.log := by
  simpa using weightedZeroSum_of_right_integral (c := 0) hfin hx hf hloc hb hC h (by simpa using hr)
