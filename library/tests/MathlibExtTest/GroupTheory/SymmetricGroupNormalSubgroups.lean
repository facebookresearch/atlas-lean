/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.SymmetricGroupNormalSubgroups

/-! # Tests for the normal subgroup classification in degree five -/

open Equiv.Perm

example (N : Subgroup (Equiv.Perm (Fin 5))) (hN : N.Normal)
    (hbot : N ≠ ⊥) (htop : N ≠ ⊤) : N = alternatingGroup (Fin 5) := by
  have h5 : 5 ≤ Nat.card (Fin 5) := by simp
  rcases (normal_iff_eq_bot_or_eq_alternatingGroup_or_eq_top h5 N).mp hN with h | h | h
  · exact (hbot h).elim
  · exact h
  · exact (htop h).elim

example (N : Subgroup (Equiv.Perm (Fin 5)))
    (hN : N = ⊥ ∨ N = alternatingGroup (Fin 5) ∨ N = ⊤) : N.Normal := by
  have h5 : 5 ≤ Nat.card (Fin 5) := by simp
  exact (normal_iff_eq_bot_or_eq_alternatingGroup_or_eq_top h5 N).mpr hN
