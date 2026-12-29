/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorExtrapolate

open MetaMathlibExt.Somer

-- Unit bidisk, including the boundary.
example {K L : ℕ} {a : Fin K × Fin L → ℤ} (ha : ∀ i, ‖(a i : ℂ)‖ ≤ 1)
    {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖evaluate a x y‖ ≤ (K : ℝ) * L := by
  simpa using norm_evaluate_le ha le_rfl le_rfl hx hy
