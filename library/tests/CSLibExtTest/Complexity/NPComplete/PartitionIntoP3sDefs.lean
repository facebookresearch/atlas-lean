/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoP3sDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoP3s

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoP3sInstance) :
    partitionIntoP3sDec (bitEncode i) = true ↔ WellFormed i ∧ PartitionIntoP3sFeasible i := by
  simp [partitionIntoP3sDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : PartitionIntoP3sInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- With no edges, no triple has a path, so no vertex set of size at least one is partitioned. -/
private theorem not_feasible_of_nil (n : ℕ) (hn : 0 < n) :
    ¬ PartitionIntoP3sFeasible ((n, []) : PartitionIntoP3sInstance) := by
  rintro ⟨T, hperm, -, hpath⟩
  obtain ⟨t, ht, -⟩ : ∃ t ∈ T, (⟨0, hn⟩ : Fin n) ∈ t :=
    List.mem_flatten.mp (hperm.mem_iff.mpr (List.mem_finRange _))
  obtain ⟨x, -, y, -, z, -, -, -, -, hxy, -⟩ := hpath t ht
  simp [graph_adj] at hxy

/-- The triangle is one three-vertex path `0 - 1 - 2` (the path need not be induced): the decision
problem accepts it. -/
example : partitionIntoP3sDec (bitEncode ((3, [(0, 1), (1, 2), (0,
    2)]) : PartitionIntoP3sInstance)) = true := by
  let : DecidableRel (Graph ((3, [(0, 1), (1, 2), (0, 2)]) : PartitionIntoP3sInstance)).Adj :=
      fun u v => decidable_of_iff _ (graph_adj ((3, [(0, 1), (1, 2), (0,
          2)]) : PartitionIntoP3sInstance) u v).symm
  have hw : WellFormed ((3, [(0, 1), (1, 2), (0, 2)]) : PartitionIntoP3sInstance) :=
      by unfold WellFormed; decide
  have hf : PartitionIntoP3sFeasible ((3, [(0, 1), (1, 2), (0, 2)]) : PartitionIntoP3sInstance) :=
    ⟨[[0, 1, 2]], by decide, by decide, by decide⟩
  simp [partitionIntoP3sDec, bitDecode_bitEncode, hw, hf]

/-- The path `0 - 1 - 2` is itself a three-vertex path: accepted. -/
example : partitionIntoP3sDec (bitEncode ((3, [(0, 1), (1,
    2)]) : PartitionIntoP3sInstance)) = true := by
  let : DecidableRel (Graph ((3, [(0, 1), (1, 2)]) : PartitionIntoP3sInstance)).Adj :=
      fun u v => decidable_of_iff _ (graph_adj ((3, [(0, 1), (1,
          2)]) : PartitionIntoP3sInstance) u v).symm
  have hw : WellFormed ((3, [(0, 1), (1, 2)]) : PartitionIntoP3sInstance) :=
      by unfold WellFormed; decide
  have hf : PartitionIntoP3sFeasible ((3, [(0, 1), (1, 2)]) : PartitionIntoP3sInstance) :=
    ⟨[[0, 1, 2]], by decide, by decide, by decide⟩
  simp [partitionIntoP3sDec, bitDecode_bitEncode, hw, hf]

/-- Three isolated vertices form a triple with no path: the decision problem rejects them. -/
example : WellFormed ((3, []) : PartitionIntoP3sInstance) ∧ partitionIntoP3sDec (bitEncode ((3,
    []) : PartitionIntoP3sInstance)) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [partitionIntoP3sDec, bitDecode_bitEncode, not_feasible_of_nil 3 (by decide)]⟩

/-- A repeated edge is malformed, though the path partition still works: the decision problem
rejects it. -/
example : PartitionIntoP3sFeasible ((3, [(0, 1), (1, 2), (0, 1)]) : PartitionIntoP3sInstance) ∧
    partitionIntoP3sDec (bitEncode ((3, [(0, 1), (1, 2), (0,
        1)]) : PartitionIntoP3sInstance)) = false := by
  let : DecidableRel (Graph ((3, [(0, 1), (1, 2), (0, 1)]) : PartitionIntoP3sInstance)).Adj :=
      fun u v => decidable_of_iff _ (graph_adj ((3, [(0, 1), (1, 2), (0,
          1)]) : PartitionIntoP3sInstance) u v).symm
  have hw : ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 1)]) : PartitionIntoP3sInstance) :=
      by unfold WellFormed; decide
  exact ⟨⟨[[0, 1, 2]], by decide, by decide, by decide⟩, by simp [partitionIntoP3sDec,
      bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoP3sDec [true] = false := by
  have h : bitDecode (α := PartitionIntoP3sInstance) [true] = none := rfl
  simp [partitionIntoP3sDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoP3s
