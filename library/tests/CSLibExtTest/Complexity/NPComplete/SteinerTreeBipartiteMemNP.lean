/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SteinerTreeBipartiteMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.IntegrityPreservingCutMemNP

/-!
# Tests for the bipartite unit-weight Steiner tree verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.SteinerTreeBipartiteMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)
open MetaMathlibExt.Complexity.NPComplete.SteinerTreeBipartite

example : steinerTreeBipartiteDec ∈ Cslib.Complexity.NP := steinerTreeBipartite_mem_NP

-- Test both checks on the same short witness without relying on the implementation of `side`.
private theorem accepts {x : List Bool} {i : SteinerTreeInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : SteinerTreeFeasible i) :
    ∃ w : List Bool, w.length ≤ 213 * (x.length + 1) ^ 2 ∧
      verify (x, w) = true ∧ raw x w = true := by
  obtain ⟨c, h, len⟩ := complete hx hw hf
  exact ⟨bitEncode c, len, by simp [verify, hx, h], (raw_eq hx (bitDecode_bitEncode c)).trans h⟩

-- Vertex 1 is a nonterminal joining the terminals. Vertex 3 is isolated.
private abbrev path : SteinerTreeInstance := (4, [(0, 1, 1), (2, 1, 1)], [0, 2], 2)

private def witness : Certificate :=
  ([(0, 1), (2, 1)], [(0, 1), (0, 1)], [(2, 1), (0, 1)], [(0, 0), (1, 1), (2, 2)])

example : ∃ w : List Bool, w.length ≤ 213 * ((bitEncode path).length + 1) ^ 2 ∧
    verify (bitEncode path, w) = true ∧ raw (bitEncode path) w = true := by
  apply accepts (bitDecode_bitEncode path)
  · have colors : GraphColoring.Verification.ok 4 2 witness.1 witness.2.1 = true := by decide
    exact ⟨by simp [SteinerTree.WellFormed], by decide,
      (GraphColoring.Verification.sound colors).2, by decide, by decide⟩
  · refine ⟨path.2.1, .refl _, by decide, by decide, ?_⟩
    have left : (SteinerTree.Graph path path.2.1).Adj 0 1 := ⟨by decide, .inl (by decide)⟩
    have right : (SteinerTree.Graph path path.2.1).Adj 2 1 := ⟨by decide, .inl (by decide)⟩
    intro a ha ha' b hb hb'
    simp at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact .refl _
    · exact left.reachable.trans right.symm.reachable
    · exact right.reachable.trans left.symm.reachable
    · exact .refl _

-- A singleton component works even without terminals, but the budget must be positive.
example : ∃ c, check (1, [], [], 1) c = true := by
  have hw : WellFormed (1, [], [], 1) := by
    refine ⟨by simp [SteinerTree.WellFormed], by simp, ?_, by decide, by decide⟩
    exact (GraphColoring.Verification.sound (n := 1) (K := 2) (es := []) (cs := [])
      (by decide)).2
  obtain ⟨c, h, -⟩ := complete (bitDecode_bitEncode _) hw ⟨[], .refl _, by decide, by simp⟩
  exact ⟨c, h⟩

example : check (1, [], [], 0) ([], [], [], [(0, 0)]) = false := by decide
example : check (0, [], [], 1) ([], [], [], []) = false := by decide

-- Too few edges in the budget, a repeated terminal, or a non-unit weight.
example : check (4, path.2.1, [0, 2], 1) witness = false := by decide
example : check (4, path.2.1, [0, 0], 2) witness = false := by decide
example : check (4, [(0, 1, 2), (2, 1, 1)], [0, 2], 2) witness = false := by decide

-- No possible root has a descending step from every other vertex with this missing edge.
example : check path (witness.1, witness.2.1, [(0, 1)], witness.2.2.2) = false := by
  rw [← Bool.not_eq_true, check, Bool.and_eq_true]
  intro h
  have root := (IntegrityPreservingCut.side_iff.mp h.2).2.2
  revert root
  decide

-- An invented shortcut and inconsistent colours at the shared vertex.
example : check path (witness.1, witness.2.1, [(0, 2)], [(0, 0), (2, 1)]) = false := by decide
example : check path (witness.1, [(0, 1), (1, 0)], witness.2.2) = false := by decide

-- The colours must work on the whole input, not just on the selected edges.
example : check (3, [(0, 1, 1), (1, 2, 1), (2, 0, 1)], [0], 1)
    ([(0, 1), (1, 2), (2, 0)], [(0, 1), (1, 0), (0, 1)], [], [(0, 0)]) = false := by decide

-- The decoder accepts a noncanonical binary vertex count of two.
private def noncanonical :=
  delimit [false] ++ bitEncode (([], [1], 1) : List (ℕ × ℕ × ℕ) × List ℕ × ℕ)

example : ∃ w : List Bool, w.length ≤ 213 * (noncanonical.length + 1) ^ 2 ∧
    verify (noncanonical, w) = true ∧ raw noncanonical w = true := by
  apply accepts (i := (2, [], [1], 1)) rfl
  · refine ⟨by simp [SteinerTree.WellFormed], by simp, ?_, by decide, by decide⟩
    exact (GraphColoring.Verification.sound (n := 2) (K := 2) (es := []) (cs := [])
      (by decide)).2
  · exact ⟨[], .refl _, by decide, by simp⟩

-- Truncated input or certificate frames cannot be ignored.
example : verify ([true], bitEncode witness) = false := by
  have hx : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [verify, hx]

example : verify (bitEncode path, [true]) = false := by
  have hw : bitDecode (α := Certificate) [true] = none := rfl
  simp [verify, hw]

end CSLibExtTest.Complexity.NPComplete.SteinerTreeBipartiteMemNP
