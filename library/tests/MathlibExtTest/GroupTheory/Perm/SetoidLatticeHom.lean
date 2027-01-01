/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.EquivFin
import MathlibExt.GroupTheory.Perm.SetoidLatticeHom

/-!
# Young subgroups of small partitions
-/

open Equiv.Perm

-- The one-class partition gives the whole symmetric group, the partition into points the trivial
-- group.
example (α : Type) [Finite α] : setoidLatticeHom α ⊤ = ⊤ := by
  ext g
  simp [Setoid.top_def]

example (α : Type) [Finite α] : setoidLatticeHom α ⊥ = ⊥ := by
  ext g
  simp [Equiv.Perm.ext_iff, Subgroup.mem_bot]

-- For the partition `{0, 1}, {2}` of three points, the swap of `0` and `1` is in the Young
-- subgroup and the swap of `1` and `2` is not.
example : Equiv.swap 0 1 ∈ setoidLatticeHom (Fin 3) (Setoid.ker (· = 2)) := by
  rw [mem_setoidLatticeHom]
  simp only [Setoid.ker_def]
  decide

example : Equiv.swap 1 2 ∉ setoidLatticeHom (Fin 3) (Setoid.ker (· = 2)) := by
  rw [mem_setoidLatticeHom]
  simp only [Setoid.ker_def]
  decide
