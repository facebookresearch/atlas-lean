/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.SymmetricGroupCenterTrivial
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for `SymmetricGroupCenterTrivial`
-/

open WantedExt.GroupTheory.SymmetricGroupCenterTrivialWanted

-- Exact signature check matching the retired `WantedExt` declaration.
example : ∀ (n : ℕ), 3 ≤ n → Subgroup.center (Equiv.Perm (Fin n)) = ⊥ :=
  symmetricGroup_center_eq_bot

-- Boundary case n = 3: center is trivial and a transposition is not central.
example : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ :=
  symmetricGroup_center_eq_bot 3 (le_refl 3)

example : Equiv.swap (0 : Fin 3) 1 ∉ Subgroup.center (Equiv.Perm (Fin 3)) := by
  rw [symmetricGroup_center_eq_bot 3 (le_refl 3), Subgroup.mem_bot]
  intro h
  have h0 : Equiv.swap (0 : Fin 3) 1 0 = 0 := congrArg (fun σ => σ 0) h
  simp at h0

-- Higher degrees n = 4 and n = 5.
example : Subgroup.center (Equiv.Perm (Fin 4)) = ⊥ :=
  symmetricGroup_center_eq_bot 4 (by omega)

example : Subgroup.center (Equiv.Perm (Fin 5)) = ⊥ :=
  symmetricGroup_center_eq_bot 5 (by omega)

-- Sharpness at n = 2: S_2 is abelian and nontrivial, so its center is not trivial.
private lemma perm_fin_two_comm : ∀ a b : Equiv.Perm (Fin 2), a * b = b * a := by decide

example : Equiv.swap (0 : Fin 2) 1 ∈ Subgroup.center (Equiv.Perm (Fin 2)) :=
  Subgroup.mem_center_iff.mpr fun σ => perm_fin_two_comm σ (Equiv.swap 0 1)

example : Subgroup.center (Equiv.Perm (Fin 2)) ≠ ⊥ := by
  intro h
  have hmem : Equiv.swap (0 : Fin 2) 1 ∈ Subgroup.center (Equiv.Perm (Fin 2)) :=
    Subgroup.mem_center_iff.mpr fun σ => perm_fin_two_comm σ (Equiv.swap 0 1)
  rw [h, Subgroup.mem_bot] at hmem
  have h0 : Equiv.swap (0 : Fin 2) 1 0 = 0 := congrArg (fun τ => τ 0) hmem
  simp at h0

-- Degenerate cases n = 0 and n = 1: the group is trivial, so the center is also ⊥.
example : Subgroup.center (Equiv.Perm (Fin 0)) = ⊥ := by
  rw [eq_bot_iff]
  intro g _
  exact Subgroup.mem_bot.mpr (Subsingleton.elim g 1)

example : Subgroup.center (Equiv.Perm (Fin 1)) = ⊥ := by
  rw [eq_bot_iff]
  intro g _
  exact Subgroup.mem_bot.mpr (Subsingleton.elim g 1)
