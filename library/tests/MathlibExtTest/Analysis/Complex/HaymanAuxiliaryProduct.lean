/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.Complex.HaymanAuxiliaryProduct

/-! # Tests of the Hayman auxiliary functions of a product -/

namespace MathlibExtTest.Analysis.Complex.HaymanAuxiliaryProduct

open Filter MetaMathlibExt

-- The auxiliary function `a` of `exp` is `a(r) = r`.
private theorem haymanAuxiliaryA_exp : haymanAuxiliaryA Complex.exp = fun r => r := by
  funext r
  simp [haymanAuxiliaryA, Complex.deriv_exp, Complex.exp_ne_zero]

-- The auxiliary function `b` of `exp` is `b(r) = r`.
private theorem haymanAuxiliaryB_exp : haymanAuxiliaryB Complex.exp = fun r => r := by
  funext r
  simp [haymanAuxiliaryB, haymanAuxiliaryA_exp]

-- `exp` is a positive real number at every real radius.
private theorem exp_pos_real : ∀ᶠ r : ℝ in atTop,
    0 < (Complex.exp r).re ∧ (Complex.exp r).im = 0 :=
  Eventually.of_forall fun r => by simp [Complex.exp_ofReal_re, Real.exp_pos]

-- For `exp · exp`, the auxiliary functions are eventually `2 r`, and both tend to `+∞`.
example : (∀ᶠ r : ℝ in atTop, haymanAuxiliaryA (Complex.exp * Complex.exp) r = r + r ∧
      haymanAuxiliaryB (Complex.exp * Complex.exp) r = r + r) ∧
    Tendsto (haymanAuxiliaryA (Complex.exp * Complex.exp)) atTop atTop ∧
      Tendsto (haymanAuxiliaryB (Complex.exp * Complex.exp)) atTop atTop := by
  have h := haymanAuxiliary_mul Complex.differentiable_exp Complex.differentiable_exp
    exp_pos_real exp_pos_real
  simp only [haymanAuxiliaryA_exp, haymanAuxiliaryB_exp] at h
  exact ⟨h.1, h.2 tendsto_id tendsto_id tendsto_id tendsto_id⟩

end MathlibExtTest.Analysis.Complex.HaymanAuxiliaryProduct
