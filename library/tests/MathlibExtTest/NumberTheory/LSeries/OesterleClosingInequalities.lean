/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleClosingInequalities

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleClosingInequalities`. -/

namespace OesterleClosingInequalitiesTest

#check @MetaMathlibExt.OesterleFundamentalIdentity.oesterle_closing_inequalities

open MetaMathlibExt.OesterleFundamentalIdentity in
-- Functions that agree on `Re s > 1` have the same integral on `Re s = 2`.
example (d M : ℝ) (ψ : ℕ → ℂ) (H₁ H₂ : ℂ → ℂ) (hH : ∀ s : ℂ, 1 < s.re → H₁ s = H₂ s) :
    oesterleIntegral d M ψ H₁ 2 = oesterleIntegral d M ψ H₂ 2 :=
  oesterleIntegral_congr (a := 1) (by norm_num) hH

end OesterleClosingInequalitiesTest
