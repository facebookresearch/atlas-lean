/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.HamiltonianBook.Interpolation
import Mathlib.Tactic.NormNum

namespace MathlibExt.GraphTheory.HamiltonianBook

-- A long chord and a unit edge on the same page can share their left endpoint.
example {p : ℝ × ℝ} (h : p ∈ SimpleGraph.Segment (0, 0) (2, 4))
    (h' : p ∈ SimpleGraph.Segment (0, 0) (1, 1)) : p = (0, 0) := by
  let y : ℕ → ℝ := fun x => (x : ℝ) ^ 2
  have hl : Fits y 0 2 0 := by
    intro j hj hk
    obtain rfl : j = 1 := by omega
    norm_num [y]
  have hs : Fits y 0 1 0 := by intro j hj hk; omega
  have hm := chords_meet y (by decide) (by decide) (by decide) hl hs (by omega)
  norm_num [y] at hm
  rcases hm.1 ⟨h, h'⟩ with h₀ | h₂
  · exact h₀
  rcases hm.2 ⟨h, h'⟩ with h₀ | h₁
  · exact h₀
  norm_num at h₂ h₁
  rw [h₂] at h₁
  norm_num at h₁

end MathlibExt.GraphTheory.HamiltonianBook
