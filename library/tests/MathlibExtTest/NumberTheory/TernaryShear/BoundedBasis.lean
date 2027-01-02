/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryShear.BoundedBasis

/-! # Compact representatives of separated shears -/

open MathlibExt.NumberTheory.TernaryShear Matrix Set

example {g : Mat} (h : |g.det| = 1) {δ : ℝ} (hp : 0 < δ)
    (hs : ∀ t, Separated δ (U t * g)) :
    ∃ K : Set Mat, IsCompact K ∧ ∀ t, ∃ γ : Change, U t * g * basis γ ∈ K := by
  obtain ⟨K, hk, _, hr⟩ := bounded_basis zero_lt_one hp
  exact ⟨K, hk, fun t => hr _ (by simpa [det_mul] using h) (hs t)⟩
