/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Nominal.SingletonPartition

namespace Cslib.Nominal.SingletonPartition.Tests

-- A transposition carries one cell to a different cell, so a single representative suffices.
example : Equiv.swap 0 7 • cell (0 : ℕ) = cell 7 := by simp
example : (cell (0 : ℕ)).carrier ≠ (cell 7).carrier := by
  intro h
  exact (by decide : (0 : ℕ) ≠ 7) (Set.singleton_injective h)

-- The singleton partition of ℕ is covered by its one-orbit family, but no finite
-- subfamily of these cells covers ℕ.
example : ¬∃ F : Finset (FSSet ℕ ℕ), (F : Set _) ⊆ Set.range (cell (Atom := ℕ)) ∧
    (⋃ c ∈ F, c.carrier) = Set.univ := by
  obtain ⟨hinf, _, _, _, hne, hd, hc⟩ := infinite_partition (Atom := ℕ)
  exact fun h => hinf ((finite_partition_iff_subcover hne hd hc).mpr h)

-- A finite cover of the two singletons of `Bool` must include both indices.
example (F : Finset Bool) (h : (⋃ b ∈ F, ({b} : Set Bool)) = Set.univ) : F = {false, true} := by
  have hset := eq_coe_of_partition_subcover (K := fun b : Bool => ({b} : Set Bool))
    (P := Set.univ) (fun b _ => ⟨b, rfl⟩) (fun _ _ _ _ h => Set.disjoint_singleton.mpr h)
    (Set.subset_univ _) h
  ext b
  have hb := hset ▸ (Set.mem_univ b)
  cases b <;> simpa using hb

end Cslib.Nominal.SingletonPartition.Tests
