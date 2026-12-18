/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoTriangles

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoTrianglesInstance) :
    partitionIntoTrianglesDec (bitEncode i) = true ↔ WellFormed i ∧
        PartitionIntoTrianglesFeasible i := by
  simp [partitionIntoTrianglesDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : PartitionIntoTrianglesInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- In the path `0 - 1 - 2` the triple holding `0` holds all three vertices, and `0, 2` are not
adjacent, so it is not a triangle. -/
private theorem path_not_feasible :
    ¬ PartitionIntoTrianglesFeasible ((3, [(0, 1), (1, 2)]) :
      PartitionIntoTrianglesInstance) := by
  rintro ⟨T, hperm, hlen, htri⟩
  obtain ⟨t, ht, h0⟩ : ∃ t ∈ T, (0 : Fin 3) ∈ t :=
    List.mem_flatten.mp (hperm.mem_iff.mpr (List.mem_finRange _))
  obtain ⟨hl, hnd⟩ := hlen t ht
  have huniv : t.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd, hl]; simp)
  have h2 : (2 : Fin 3) ∈ t := List.mem_toFinset.mp (huniv ▸ Finset.mem_univ _)
  exact absurd (htri t ht 0 h0 2 h2 (by decide)) (by rw [graph_adj]; decide)

/-- Two disjoint triangles split into `{0, 1, 2}` and `{3, 4, 5}`: the decision problem accepts. -/
example : partitionIntoTrianglesDec (bitEncode ((6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3,
    5)]) : PartitionIntoTrianglesInstance)) = true := by
  let : DecidableRel (Graph ((6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3,
      5)]) : PartitionIntoTrianglesInstance)).Adj := fun u v => decidable_of_iff _ (graph_adj ((6,
          [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3,
              5)]) : PartitionIntoTrianglesInstance) u v).symm
  have hw : WellFormed ((6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3,
      5)]) : PartitionIntoTrianglesInstance) := by unfold WellFormed; decide
  have hf : PartitionIntoTrianglesFeasible ((6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3,
      5)]) : PartitionIntoTrianglesInstance) :=
    ⟨[[0, 1, 2], [3, 4, 5]], by decide, by decide, by decide⟩
  simp [partitionIntoTrianglesDec, bitDecode_bitEncode, hw, hf]

/-- The path `0 - 1 - 2` is a three-vertex path but not a triangle: the decision problem rejects
it. -/
example : WellFormed ((3, [(0, 1), (1, 2)]) : PartitionIntoTrianglesInstance) ∧
    partitionIntoTrianglesDec (bitEncode ((3, [(0, 1), (1,
        2)]) : PartitionIntoTrianglesInstance)) = false :=
  ⟨by unfold WellFormed; decide, by simp [partitionIntoTrianglesDec, bitDecode_bitEncode,
      path_not_feasible]⟩

/-- A repeated edge is malformed, though the triangle still partitions: the decision problem
rejects it. -/
example : PartitionIntoTrianglesFeasible ((3, [(0, 1), (1, 2), (0, 2), (0,
    1)]) : PartitionIntoTrianglesInstance) ∧
    partitionIntoTrianglesDec (bitEncode ((3, [(0, 1), (1, 2), (0, 2), (0,
        1)]) : PartitionIntoTrianglesInstance)) = false := by
  let : DecidableRel (Graph ((3, [(0, 1), (1, 2), (0, 2), (0,
      1)]) : PartitionIntoTrianglesInstance)).Adj := fun u v => decidable_of_iff _ (graph_adj ((3,
          [(0, 1), (1, 2), (0, 2), (0, 1)]) : PartitionIntoTrianglesInstance) u v).symm
  have hw : ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 2), (0,
      1)]) : PartitionIntoTrianglesInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨[[0, 1, 2]], by decide, by decide, by decide⟩, by simp [partitionIntoTrianglesDec,
      bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoTrianglesDec [true] = false := by
  have h : bitDecode (α := PartitionIntoTrianglesInstance) [true] = none := rfl
  simp [partitionIntoTrianglesDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoTriangles
