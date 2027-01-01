/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.SieveScales

open MathlibExt.NumberTheory.PrimeClosure

example (k : ℕ) (θ : ℝ) :
    ∃ (Y : ℝ) (r : ℚ), Scaled (2 ^ scalePower k) θ 2 (2 ^ (2 * k + 5)) Y r := by
  obtain ⟨_, _, _, _, _, h⟩ := prefix_bounds
  obtain ⟨Y, r, hs, _⟩ := h k (2 ^ scalePower k) 2 θ le_rfl (by push_cast; rfl)
  exact ⟨Y, r, hs⟩
