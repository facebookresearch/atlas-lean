/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.PointwiseProduct

/-! # The terminal cutoff and a normalized power at its threshold -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example {m : ℕ} (β α : Fin m → ℝ) (L D B t : ℝ) :
    layerTerm β α 1 L 0 D B 0 (fun _ => 1) t = Real.exp (64 * D + B + 4) := by
  simp [layerTerm, blockSize, layerProduct]

example {m : ℕ} (β α : Fin m → ℝ) (L t : ℝ)
    (h : ‖layerValue β α 1 L 0 0 t‖ = 1) :
    1 ≤ ‖layerPower β α 1 L 0 0 t‖ := by
  exact one_le_layerPower one_pos (by simp [blockSize, h])

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
