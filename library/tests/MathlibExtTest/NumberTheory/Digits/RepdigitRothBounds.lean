/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.RepdigitRothBounds

open MathlibExt.NumberTheory.NearRepdigit

-- A compatible sequence of C-roots satisfying the size bound has bounded range.
example {l : ℕ} {C : ℤ} (hl : 0 < l) (hC : C ≠ 0) (z : ℕ → ℕ)
    (hsize : ∀ u, 7 / 5 * Real.log (z u) ≤ (u : ℝ) * Real.log 10)
    (hroot : ∀ u, (z u : ℤ) ^ l ≡ C [ZMOD (10 : ℤ) ^ u])
    (hcompat : ∀ u v, u ≤ v → (10 : ℤ) ^ u ∣ (z v : ℤ) - z u) :
    ∃ N : ℕ, ∀ u, z u < N := by
  have hs : ∀ x u : ℕ, x = z u → 7 / 5 * Real.log x ≤ (u : ℝ) * Real.log 10 := by
    rintro _ u rfl
    exact hsize u
  obtain ⟨N, hN⟩ := bounded_reciprocal_approximations hl hC (fun x u ↦ x = z u) hs
    (fun t B ↦ ⟨z (max t B), (hroot _).of_dvd (pow_dvd_pow _ (le_max_right _ _)), by
      rintro _ u rfl ht
      exact hcompat _ _ (ht.trans (le_max_left _ _))⟩)
  exact ⟨N, fun u ↦ hN _ u rfl⟩
