/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauHeight

open MetaMathlibExt.Landau

-- The cutoff excludes a zero exactly on the upper edge.
example {f : ℂ → ℂ} {t : ℝ} (h : ∀ z : ℂ, f z = 0 → t ≤ z.im) (A B x : ℝ) :
    weightedZeroSum f A B x t = 0 := by
  have he : {z : ℂ | A < z.re ∧ z.re < B ∧ 0 < z.im ∧ z.im < t ∧ f z = 0} = ∅ := by
    exact Set.eq_empty_iff_forall_notMem.mpr fun z ⟨_, _, _, ht, hz⟩ ↦ (h z hz).not_gt ht
  rw [weightedZeroSum, he, finsum_mem_empty]
