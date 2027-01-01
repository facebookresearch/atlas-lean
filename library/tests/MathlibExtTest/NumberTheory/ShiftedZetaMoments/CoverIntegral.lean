/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.CoverIntegral

/-! # Continuity of the sum with one layer and zero weights -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example {T R : ℝ} (hT : 1 < T) (α : Fin 1 → ℝ)
    (hR : ∀ S : Finset ℕ, Real.exp (∑ p ∈ S, primeCost (fun _ => 0) α (Real.log T) p) ≤ R) :
    Continuous (layerCover (fun _ => 0) α 4 (Real.log T) 1 1 0) := by
  exact (integral_layerCover (fun _ => le_rfl) le_rfl hT le_rfl (by norm_num) hR 1 0).1

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
