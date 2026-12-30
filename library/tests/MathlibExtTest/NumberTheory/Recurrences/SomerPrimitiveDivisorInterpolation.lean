/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorInterpolation

open MetaMathlibExt.Somer

-- The estimate applies even at a node, where the divided difference needs its extension.
example {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : ∀ z : ℂ, ‖z‖ = 16 → ‖f z‖ ≤ 1)
    (h₀ : f 0 = 0) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖f z‖ ≤ 1 / 4 := by
  simpa using norm_le_of_separated_nodes ({()} : Finset Unit) (fun _ ↦ 0) (d := 1) (n := 1)
    one_pos zero_le_one (by simp) (by simp) hf (ε := 0) le_rfl (H := 1) (by simpa using h)
    (by simp [h₀]) hz
