/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MatchingCutDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MatchingCut

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MatchingCutInstance) :
    matchingCutDec (bitEncode i) = true ↔ WellFormed i ∧ MatchingCutFeasible i := by
  simp [matchingCutDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : MatchingCutInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The path `0 - 1 - 2`. -/
private abbrev path : MatchingCutInstance := (3, [(0, 1), (1, 2)])

/-- Coloring `0` red and `1, 2` blue cuts only the edge `0 1`, a matching: the decision problem
accepts the path. -/
example : matchingCutDec (bitEncode path) = true := by
  let : DecidableRel (Graph path).Adj := fun u v => decidable_of_iff _ (graph_adj path u v).symm
  have hw : WellFormed path := by unfold WellFormed; decide
  have hf : MatchingCutFeasible path := ⟨![true, false, false], by unfold IsDecomposition; decide⟩
  simp [matchingCutDec, bitDecode_bitEncode, hw, hf]

/-- The triangle `0 - 1 - 2 - 0`. -/
private abbrev triangle : MatchingCutInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- In a triangle with both colors, the vertex alone in its color has two neighbours of the other
color: no matching cut, and the decision problem rejects. -/
example : WellFormed triangle ∧ matchingCutDec (bitEncode triangle) = false := by
  let : DecidableRel (Graph triangle).Adj := fun u v =>
    decidable_of_iff _ (graph_adj triangle u v).symm
  have hf : ¬ MatchingCutFeasible triangle := by
    unfold MatchingCutFeasible IsDecomposition
    decide
  exact ⟨by unfold WellFormed; decide, by simp [matchingCutDec, bitDecode_bitEncode, hf]⟩

/-- A single vertex cannot use both colors, so it has no matching cut. -/
example : WellFormed ((1, []) : MatchingCutInstance) ∧ ¬ MatchingCutFeasible ((1,
    []) : MatchingCutInstance) := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  rintro ⟨c, ⟨v, hv⟩, ⟨w, hw⟩, -⟩
  rw [Subsingleton.elim v w] at hv
  simp_all

/-- Two isolated vertices colored red and blue cut no edge: the disconnected graph is accepted. -/
example : matchingCutDec (bitEncode ((2, []) : MatchingCutInstance)) = true := by
  have hw : WellFormed ((2, []) : MatchingCutInstance) := by unfold WellFormed; decide
  have hf : MatchingCutFeasible ((2, []) : MatchingCutInstance) :=
    ⟨![true, false], ⟨0, rfl⟩, ⟨1, rfl⟩, fun v w _ h => by simp [graph_adj] at h⟩
  simp [matchingCutDec, bitDecode_bitEncode, hw, hf]

/-- A repeated edge is malformed, though the path's matching cut still works: the decision problem
rejects it. -/
example : matchingCutDec (bitEncode ((3, [(0, 1), (1, 2), (0,
    1)]) : MatchingCutInstance)) = false := by
  have hw : ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 1)]) : MatchingCutInstance) :=
      by unfold WellFormed; decide
  simp [matchingCutDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : matchingCutDec [true] = false := by
  have h : bitDecode (α := MatchingCutInstance) [true] = none := rfl
  simp [matchingCutDec, h]

end MetaMathlibExt.Complexity.NPComplete.MatchingCut
