/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.LayerIntegral

/-! # Integral estimate without an exceptional factor -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example {m : ℕ} {β α : Fin m → ℝ} {T R : ℝ} (J : ℕ) (ht : 1 < T)
    (hβ : ∀ k, 0 ≤ β k)
    (hR : ∀ S : Finset ℕ, Real.exp (∑ p ∈ S, primeCost β α (Real.log T) p) ≤ R) :
    (∫ t in T..2 * T, layerTerm β α 4 (Real.log T) J 0 0 0 (fun _ => 1) t) ≤
      Real.exp 4 * (5 * T * R) := by
  have h := integral_layerTerm hβ (b := 4) le_rfl ht hR J 0 0 0 BlockBound.one
    (div_nonneg (Real.log_pos ht).le (by norm_num)) (by simp)
  simpa using h.2

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
