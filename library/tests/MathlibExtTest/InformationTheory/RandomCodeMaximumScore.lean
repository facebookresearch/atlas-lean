/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RandomCodeMaximumScore
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open InformationTheory Finset

-- For two independent fair binary code letters through a noiseless bit channel,
-- the optimal mean success is 3/4, because equal code letters collide half the time.
example : let W := fun x y : Bool => if x=y then 1 else (0 : ℕ)
    let win := fun (C : Fin 2 → Bool) (d : Bool → Fin 2) => ∑ y, W (C (d y)) y
    ∃ d : (Fin 2 → Bool) → Bool → Fin 2,
      (∀ C, IsGreatest (Set.range (win C)) (win C (d C))) ∧
      (∑ C, (∏ _i : Fin 2, (1/2:ℝ)) * (win C (d C) : ℝ))/2 = 3/4 := by
  intro W win
  obtain ⟨d,hd,h⟩ := random_code_maximum_score (fun _ : Bool => (1/2:ℝ))
    (by norm_num) W 1 2 (by decide) (by intro x y; dsimp only [W]; split_ifs <;> decide)
  refine ⟨d,hd,?_⟩
  have rhs : (∑ y : Bool, ∑ k ∈ range 1,
      (1-(∑ x : Bool, if W x y ≤ k then (1/2:ℝ) else 0)^2)) = 3/2 := by
    norm_num [W,Fintype.sum_bool]
  change _ = _ at h
  rw [h,rhs]; norm_num
