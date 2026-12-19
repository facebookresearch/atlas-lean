/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EndpointPolarization

/-! # A stopped tree whose favorable bit switches after the first move -/

namespace MathlibExtTest.InformationTheory.EndpointPolarization

open MathlibExt.InformationTheory.EndpointPolarization

-- Below 1/2, repeating the last bit sends the value to zero; changing the bit doubles it.
-- The root treats false as its last bit. Only the chronological path true, false reaches 1/2,
-- after which the value stays there.
private noncomputable def tree : List Bool → ℝ
  | [] => 1 / 8
  | b :: w => if tree w = 1 / 2 then 1 / 2 else if b = w.head?.getD false then 0 else 2 * tree w

private theorem values (w : List Bool) :
    tree w = 0 ∨ tree w = 1 / 8 ∨ tree w = 1 / 4 ∨ tree w = 1 / 2 := by
  induction w with
  | nil => norm_num [tree]
  | cons b w ih =>
    rcases ih with h | h | h | h <;> by_cases hb : b = w.head?.getD false <;> norm_num [tree, h, hb]

private theorem fair (w : List Bool) : tree (false :: w) + tree (true :: w) = 2 * tree w := by
  by_cases h : tree w = 1 / 2 <;> cases hb : w.head?.getD false <;> norm_num [tree, h, hb]

-- Verify the martingale and endpoint assumptions for τ = γ = 1/2.
example (j : ℕ) :
    fairChance (fun w ↦ tree w ∈ Set.Ioo ((1 / 2 : ℝ) ^ (2 * j)) (1 - (1 / 2 : ℝ) ^ (2 * j)))
      j [] ≤ 1 / 4 + (15 / 16 : ℝ) ^ j := by
  have hr (w : List Bool) : 0 ≤ tree w ∧ tree w ≤ 1 / 2 := by
    rcases values w with h | h | h | h <;> norm_num [h]
  have h := endpoint_polarization tree (γ := 1 / 2) (τ := 1 / 2) (lam := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (fun w ↦ ⟨(hr w).1, (hr w).2.trans (by norm_num)⟩)
    fair (fun w hw ↦ ?_) (fun w hw ↦ False.elim (by linarith [(hr w).2]))
    (Or.inl (by simp [tree])) j
  · norm_num at h ⊢; exact h
  · refine ⟨w.head?.getD false, ?_⟩
    simp only [tree, ite_eq_right hw.ne]
    exact div_nonneg (hr w).1 (by positivity)

-- At depth two exactly one of the four paths ends in the strict interval (1/16, 15/16).
example : fairChance (fun w ↦ tree w ∈ Set.Ioo (1 / 16 : ℝ) (15 / 16)) 2 [] = 1 / 4 := by
  norm_num [fairChance, tree, Set.mem_Ioo]

end MathlibExtTest.InformationTheory.EndpointPolarization
