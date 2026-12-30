/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.Internal.EdgeSetRootedMinor
import Mathlib.Data.Fintype.Powerset

namespace MathlibExtTest.Combinatorics.Graph.EdgeSetRootedMinor

open MetaMathlibExt EdgeSet

/-- The three edges of a path with vertices `0`, `1`, `2`, `3`. -/
private def pathEnds : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {2, 3}

private theorem boundary_zero : boundary pathEnds {0} = {1} := by
  ext v
  rw [mem_boundary]
  revert v
  decide

private theorem boundary_one : boundary pathEnds {1} = {1, 2} := by
  ext v
  rw [mem_boundary]
  revert v
  decide

private theorem boundary_zero_one : boundary pathEnds {0, 1} = {2} := by
  ext v
  rw [mem_boundary]
  revert v
  decide

-- The first edge is a rooted minor of the first two: contract the second.
example : IsRootedMinor pathEnds {0} {0, 1} := by
  refine isRootedMinor_of_linked (by decide) (by simp [boundary_zero, boundary_zero_one]) ?_
  intro A h h'
  have : A = {0} ∨ A = {0, 1} := by
    revert A
    decide
  rcases this with rfl | rfl <;> simp [boundary_zero, boundary_zero_one]

-- Rooted minors have boundaries of the same size.
example : ¬IsRootedMinor pathEnds {0} {1} := by
  rintro ⟨h, -⟩
  simp [boundary_zero, boundary_one] at h

-- In every infinite sequence of edges with at most two ends, one is a rooted minor of a later one.
example {V Ω : Type*} [DecidableEq V] [DecidableEq Ω] {inc : Ω → Finset V}
    (h : ∀ ω, (inc ω).card ≤ 2) (f : ℕ → Ω) : ∃ i j, i < j ∧ IsRootedMinor inc {f i} {f j} :=
  exists_isRootedMinor_of_isBranchDecomposition (w := 2) h (t := fun i ↦ .leaf {f i}) fun i ↦
    ⟨by simp, (Finset.card_le_card (boundary_subset_verts _)).trans (by simpa [verts] using h (f i))⟩

end MathlibExtTest.Combinatorics.Graph.EdgeSetRootedMinor
