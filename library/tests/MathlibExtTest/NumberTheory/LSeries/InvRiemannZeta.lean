/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.InvRiemannZeta

/-! Tests for `MathlibExt.NumberTheory.LSeries.InvRiemannZeta`. -/

open MetaMathlibExt

namespace InvRiemannZetaTest

#check @differentiableOn_invRiemannZeta
#check @hasDerivAt_invRiemannZeta_one
#check @exists_norm_invRiemannZeta_le_rpow

/-- The value at the pole is `0`. -/
example : invRiemannZeta 1 = 0 := by simp [invRiemannZeta]

/-- Off the pole, `invRiemannZeta` is `1/ζ`. -/
example : invRiemannZeta 2 = (riemannZeta 2)⁻¹ := by
  simp [invRiemannZeta, show (2 : ℂ) ≠ 1 by norm_num]

/-- `invRiemannZeta` has a simple zero at `s = 1`. -/
example : invRiemannZeta 1 = 0 ∧ deriv invRiemannZeta 1 ≠ 0 :=
  ⟨by simp [invRiemannZeta], by rw [deriv_invRiemannZeta_one]; exact one_ne_zero⟩

end InvRiemannZetaTest
