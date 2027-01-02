/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TriangleRamseyMinimal.Potential
import Mathlib.Tactic.NormNum

namespace MathlibExt.Combinatorics.TriangleRamseyMinimal

private noncomputable def coin : Weights Bool where
  mass _ := 1 / 2
  nonneg _ := by norm_num
  total := by norm_num [Fintype.sum_bool]

-- A large downward jump is allowed, even at slope one.
example : coin.mean (fun i ↦ Real.exp (1 * (if i then 1 else -3))) ≤
    Real.exp (1 * (-1) + 1 ^ 2 * 5) := by
  apply coin.mean_exp_le (fun i ↦ if i then 1 else -3) zero_le_one
  · intro i
    cases i <;> norm_num
  all_goals norm_num [Weights.mean, coin, Fintype.sum_bool]

-- One move is a hit. The opposite move disables the other test.
example (b : ℝ) :
    ∃ a : Bool, 0 < coin.mass a ∧
      (∑ i : Bool, if i then charge 1 (-(b + 1 / 4)) (-(0 + if a then 1 else 0))
        else if a then charge 1 0 0 else 0) ≤
      ∑ i : Bool, if i then charge 1 (-b) (-0) else charge 1 0 0 := by
  apply coin.simultaneous
  intro i _
  cases i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h := coin.guarded (fun _ ↦ 0) (Q := fun a ↦ a = true) (P := True)
      (x := 0) (y := fun _ ↦ 0) (θ := 1) (u := 0) (v := 0) (b := 0) (b' := 0)
      zero_le_one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    simpa using h
  · simp only [↓reduceIte]
    apply coin.fresh (fun a ↦ if a then 1 else 0)
    · intro a
      cases a <;> simp
    · norm_num [coin, Weights.mean, Fintype.sum_bool]

example (x : ℝ) (h : charge 1 (-0) (-x) < 1) : 0 < x := hit_pos le_rfl h

end MathlibExt.Combinatorics.TriangleRamseyMinimal
