/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CountableNoiseZeroError

open InformationTheory Set

-- For fair sign noise, the same decoder recovers every label from either possible output.
example {b : ℝ} (hb : 0 < b) : ∃ (c : ℕ → ℝ) (D : ℝ → ℕ), Measurable D ∧
    (∀ i, c i ∈ Ioo 0 b) ∧ ∀ i, D (c i + 1) = i ∧ D (c i - 1) = i := by
  let S : Set ℝ := {-1, 1}
  obtain ⟨c,D,_,md,mem,h,_⟩ := countable_noise_zero_error S (by simp [S]) b hb
  exact ⟨c,D,md,mem,fun i => ⟨h i 1 (by simp [S]),
    by simpa [sub_eq_add_neg] using h i (-1) (by simp [S])⟩⟩
