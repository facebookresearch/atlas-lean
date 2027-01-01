/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.ForbiddenPaths

open MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

example : ¬ HasK33Subdivision (⊥ : SimpleGraph ℕ) := by
  apply noSubdivision (fun x y => if x < y then 1 else 0) (fun _ _ _ => 0)
  · intro x y h
    rcases lt_or_gt_of_ne h with h | h <;> simp [h, not_lt.mpr h.le]
  · intro u v x y huv
    exact False.elim huv
