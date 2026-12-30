/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.PrimeMajorant
import Mathlib.Tactic.Linarith

/-! # The majorant at the longest permitted cutoff -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments Complex Filter

-- At l = log T / 10 the loss is bounded by an absolute constant.
example (rh : RiemannHypothesis) :
    ∃ K : ℝ, ∀ᶠ T : ℝ in atTop, riemannZeta (1 / 2 + T * I) ≠ 0 →
      Real.log ‖riemannZeta (1 / 2 + T * I)‖ ≤ (logPoly (Real.log T / 10) T).re + K := by
  obtain ⟨C, _, h⟩ := exists_log_majorant rh
  refine ⟨10 * C, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 20)] with T ht hT hl
  intro hn
  have he := ht T (Real.log T / 10) (by linarith) (by linarith) (by linarith) le_rfl hn
  have hne : Real.log T ≠ 0 := by linarith
  rwa [show C * Real.log T / (Real.log T / 10) = 10 * C by field_simp] at he

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
