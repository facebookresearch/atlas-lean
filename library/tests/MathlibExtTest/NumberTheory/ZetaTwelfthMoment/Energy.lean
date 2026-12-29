/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.Energy

open MetaMathlibExt.ZetaTwelfthMoment

-- A singleton only needs the zero-diameter estimate.
example : ∃ A C : ℝ, ∀ t ∈ Set.Icc (2 : ℝ) 12, A * logScale 4 < energy 4 4 t →
    logScale 4 ^ 2 ≤ C * (4 / 4 ^ 2) * logScale 4 ^ 3 *
      (logScale 4 / 4 + 4 * logScale 4 / 4) := by
  obtain ⟨A, C, _, _, h⟩ := large_energy
  refine ⟨A, C, fun t ht he ↦ ?_⟩
  simpa [height] using h 4 4 0 t {0} (by norm_num) le_rfl le_rfl le_rfl
    (by simp) (by norm_num [height]; exact ht) (by simp) (by simpa [height] using he)
