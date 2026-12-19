/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.BoundedDisplacementFibers

/-! # Sharp fiber bounds for a translation and a function with a flat interval -/

open Set Real

namespace BoundedDisplacementFibersTest

-- Equal bounds allow a translation. For f(x)=x−2 the prescribed fiber interval collapses.
example : ∃ x : ℝ, x - 2 = 3 ∧ x = 5 := by
  have hf : Continuous (fun x : ℝ ↦ x - 2) := continuous_id.sub continuous_const
  obtain ⟨⟨x, hx⟩, _, hsub⟩ := nonempty_compact_fiber_of_bounded_displacement
    (a := -2) (b := -2) hf (fun x ↦ by simp [sub_eq_add_neg]) 3
  have ⟨hl, hu⟩ := hsub hx
  exact ⟨x, hx, by linarith⟩

-- This function is constant on [-1,0]; distinct extremal preimages are needed.
private noncomputable def plateau (x : ℝ) := max x (min 0 (x + 1))
private lemma cont : Continuous plateau := by unfold plateau; fun_prop
private lemma strip (x : ℝ) : x ≤ plateau x ∧ plateau x ≤ x + 1 := by
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

example : (-7 : ℝ) ∈ range plateau := by
  rw [range_eq_univ_of_between_self_and_add_one cont strip]
  exact mem_univ _

example : ∃ l r : ℝ → ℝ, StrictMono l ∧ StrictMono r ∧ Function.RightInverse l plateau ∧
    Function.RightInverse r plateau ∧ l 0 = -1 ∧ r 0 = 0 := by
  have h : ∀ x, x + 0 ≤ plateau x ∧ plateau x ≤ x + 1 := by simpa only [add_zero] using strip
  obtain ⟨l, r, hml, hmr, hl, hr, he⟩ :=
    exists_strictMono_extremal_rightInverses_of_bounded_displacement cont h
  have sub := (nonempty_compact_fiber_of_bounded_displacement cont h 0).2.2
  have hL := sub (he 0).1.1
  have hR := sub (he 0).2.1
  have hleft : (-1 : ℝ) ∈ plateau ⁻¹' {0} := by norm_num [plateau]
  have hright : (0 : ℝ) ∈ plateau ⁻¹' {0} := by norm_num [plateau]
  exact ⟨l, r, hml, hmr, hl, hr,
    le_antisymm ((he 0).1.2 hleft) (by linarith [hL.1]),
    le_antisymm (by linarith [hR.2]) ((he 0).2.2 hright)⟩

end BoundedDisplacementFibersTest
