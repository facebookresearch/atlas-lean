/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauFactors

open MetaMathlibExt

-- Removing a single zero need not remove the function's other zeros.
example {U : Set ℂ} {z : ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hz : z ∈ U) (h : f z = 0) (ho : analyticOrderAt f z ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ g z ≠ 0 ∧
      ∀ w ∈ U, f w ≠ 0 → logDeriv f w =
        (analyticOrderNatAt f z : ℂ) / (w - z) + logDeriv g w := by
  obtain ⟨g, hg, hn, -, hl⟩ := exists_analytic_factor_of_finset hf {z}
    (by simpa using And.intro hz (And.intro h ho))
  exact ⟨g, hg, hn z (by simp), by simpa using hl⟩
