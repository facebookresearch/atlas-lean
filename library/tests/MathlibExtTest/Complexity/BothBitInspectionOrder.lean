/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BothBitInspectionOrder
import Mathlib.Tactic

open MathlibExt.Probability Finset

example :
    let L : List ℝ := [1/4, 3/4]
    let C := fun (f : ℝ → ℝ) (s : List ℝ) => s.foldr (fun x t => 1 + f x*t) 0
    let cost := fun u v => (1/2:ℝ)*C id u + (1-1/2)*C (fun x => 1-x) v
    ¬ ∃ s, L.Perm s ∧ ∀ u v, L.Perm u → L.Perm v → cost s s ≤ cost u v := by
  intro L C cost best
  have h := both_bit_inspection_order (1/2) (by constructor <;> norm_num) L (by
    intro x hx; simp [L] at hx; rcases hx with rfl|rfl <;> constructor <;> norm_num)
  have bad := h.2.mp best (1/4) (by simp [L]) (3/4) (by simp [L]); norm_num at bad
