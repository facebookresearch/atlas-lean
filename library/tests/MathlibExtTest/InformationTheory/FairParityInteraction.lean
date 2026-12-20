/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FairParityInteraction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open InformationTheory Finset

-- At t=1/2 every atom is positive and the pair marginals can be uniform,
-- yet the TV distance to the fair independent triple is 1/4.
example : let U := fun x y z : Bool => if (x ^^ y ^^ z) then (1/16:ℝ) else 3/16
    (∀ x y, (∑ z, U x y z) = 1/4) ∧ (∀ x y z, 0 < U x y z) ∧
      (∑ x, ∑ y, ∑ z, |U x y z - 1/8|)/2 = 1/4 := by
  intro U
  have p : U = fun x y z : Bool => if (x ^^ y ^^ z) then (1 - (1/2:ℝ))/8 else (1+1/2)/8 := by
    funext x y z; dsimp only [U]; split_ifs <;> norm_num
  have h := (fair_parity_interaction U).2 (1/2) p
  refine ⟨?_, h.1.mpr ⟨by norm_num,by norm_num⟩, ?_⟩
  · intro x y; cases x <;> cases y <;> norm_num [U,Fintype.sum_bool]
  · convert h.2 using 1; norm_num
