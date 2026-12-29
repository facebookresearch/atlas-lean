/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.Truncation

open MetaMathlibExt.ZetaTwelfthMoment Complex
open scoped ComplexConjugate

-- Recover the original polynomial without changing its cutoff or phase.
example : ∃ K : ℝ, ∀ T t : ℝ, 1 ≤ T → T / 2 ≤ t → t ≤ 3 * T →
    let s := (1 / 2 : ℂ) + t * I
    ‖((2 : ℂ) ^ (1 - s) - 1) * riemannZeta s - conj (polynomial T t)‖ ≤
      K * T ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨K, _, h⟩ := smooth_truncation
  exact ⟨K, fun T t hT ha hb ↦ by
    simpa only [polynomialAt_half, ofReal_div, ofReal_one, ofReal_ofNat] using
      h (1 / 2) T t (by norm_num) hT ha hb⟩
