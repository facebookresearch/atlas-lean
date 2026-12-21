/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.FunctionalDependencyRepairs
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for repairs under functional dependencies

Attributes `A = 0` and `B = 1`, the dependencies `A → B` and `B → A`, and the relation of the
four tuples `(1, 1)`, `(1, 2)`, `(2, 2)`, `(2, 1)`.
* `(1, 1)` conflicts with `(1, 2)` through `A → B` and with `(2, 1)` through `B → A`, and not
  with `(2, 2)`.
* `{(1, 1), (2, 2)}` is a repair, shown through the conflict graph: it is independent, and adding
  either other tuple creates an edge.
-/

namespace Cslib.Databases.FunctionalDependencyRepairsTests

open Cslib.Databases

/-- `A → B` and `B → A`, with `A = 0` and `B = 1`. -/
private def F : Finset (FD (Fin 2)) := {⟨{0}, {1}⟩, ⟨{1}, {0}⟩}

/-- The tuple `(a, b)`. -/
private def tup (a b : ℕ) : Fin 2 → ℕ := ![a, b]

/-- The relation `{(1, 1), (1, 2), (2, 2), (2, 1)}`. -/
private def r : Set (Fin 2 → ℕ) := {tup 1 1, tup 1 2, tup 2 2, tup 2 1}

/-- The candidate repair `{(1, 1), (2, 2)}`. -/
private def S : Set (Fin 2 → ℕ) := {tup 1 1, tup 2 2}

/-- `(1, 1)` and `(1, 2)` agree on `A` and differ on `B`. -/
private theorem adj_11_12 : (fdConflictGraph F).Adj (tup 1 1) (tup 1 2) := by
  rw [fdConflictGraph, SimpleGraph.fromRel_adj]
  unfold FDConflict
  decide

/-- `(1, 1)` and `(2, 1)` agree on `B` and differ on `A`. -/
private theorem adj_11_21 : (fdConflictGraph F).Adj (tup 1 1) (tup 2 1) := by
  rw [fdConflictGraph, SimpleGraph.fromRel_adj]
  unfold FDConflict
  decide

-- `(1, 1)` and `(2, 2)` differ on both attributes, so they do not conflict.
example : ¬ (fdConflictGraph F).Adj (tup 1 1) (tup 2 2) := by
  rw [fdConflictGraph, SimpleGraph.fromRel_adj]
  unfold FDConflict
  decide

-- `{(1, 1), (2, 2)}` is a repair of the relation.
example : IsFDRepair F r S := by
  rw [isFDRepair_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    simp only [S, r, Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
    tauto
  · rw [SimpleGraph.isIndepSet_iff]
    intro t ht u hu htu
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ht hu
    show ¬ (fdConflictGraph F).Adj t u
    rw [fdConflictGraph, SimpleGraph.fromRel_adj]
    unfold FDConflict
    rcases ht with rfl | rfl
    · rcases hu with rfl | rfl
      · exact absurd rfl htu
      · decide
    · rcases hu with rfl | rfl
      · decide
      · exact absurd rfl htu
  · intro y hSy hyr hy t ht
    have h11 : tup 1 1 ∈ y := hSy (by simp [S])
    have hr := hyr ht
    simp only [r, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hr with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd adj_11_12 (hy h11 ht (by decide))
    · exact Or.inr rfl
    · exact absurd adj_11_21 (hy h11 ht (by decide))

end Cslib.Databases.FunctionalDependencyRepairsTests
