/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.VisibleOrder

-- In K₄ the two extreme vertices can be inserted first, then the middle two.
example : (⊤ : SimpleGraph (Fin 4)).VisibleOrder Fin.val
    (fun i => if i.val = 0 then 0 else 4 - i.val) := by
  refine ⟨Fin.val_injective, ?_, ?_⟩
  · intro a b h
    simp only at h
    split_ifs at h <;> omega
  · intro a b c d _ _ h₁ h₂ h₃
    simp only at h₃ ⊢
    split_ifs at * <;> omega

-- Inserting from left to right hides vertex 1 under the edge 02 before 3 can reach it.
example : ¬(⊤ : SimpleGraph (Fin 4)).VisibleOrder Fin.val Fin.val := by
  intro h
  have bad := @h.2.2 0 2 1 3 (by simp) (by simp) (by decide) (by decide) (by decide)
  exact (by decide : ¬(3 : Fin 4).val ≤ max (0 : Fin 4).val (2 : Fin 4).val) bad
