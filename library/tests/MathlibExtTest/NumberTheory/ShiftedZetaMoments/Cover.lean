/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.Cover

/-! # A failure at the last layer and the case of no layers -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments Finset

example : ∃ j ∈ range 3, ∃ i ∈ range (j + 1), ¬ (i + j < 2) ∧
    ∀ k ∈ Ico (j + 1) 3, j + 1 + k < 2 := by
  exact (last_failure 3 (fun i j => i + j < 2)).resolve_left fun h =>
    (by decide : ¬ (0 + 2 < 2)) (h 2 (by decide))

example {m : ℕ} (β α : Fin m → ℝ) (b : ℕ) (L D B t : ℝ) :
    layerCover β α b L 0 D B t = layerTerm β α b L 0 D B 0 (fun _ => 1) t := by
  simp [layerCover]

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
