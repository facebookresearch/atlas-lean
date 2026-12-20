/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TreewidthCubicMemNP
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import Mathlib.Tactic.FinCases

/-! # Boundary cases for TREEWIDTH OF CUBIC GRAPHS -/

namespace CSLibExtTest.Complexity.NPComplete.TreewidthCubic

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Treewidth
open MetaMathlibExt.Complexity.NPComplete.TreewidthCubic

example : treewidthCubicDec ∈ Cslib.Complexity.NP := treewidthCubic_mem_NP

-- The graph with no vertices is cubic, and the extra empty root decomposes it.
example : treewidthCubicDec (bitEncode ((0, [], 0) : TreewidthInstance)) = true := by
  simp only [treewidthCubicDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp [WellFormed], fun v => Fin.elim0 v⟩, ?_⟩
  exact treewidthAtMost_of_rankedBags (fun _ => 0) (fun _ => ∅) (fun v => Fin.elim0 v)
    (fun v => Fin.elim0 v) (fun v => Fin.elim0 v)

-- An isolated vertex has no neighbour, so the graph is not cubic, whatever the bound.
example : treewidthCubicDec (bitEncode ((1, [], 5) : TreewidthInstance)) = false := by
  simp only [treewidthCubicDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, hc⟩, -⟩
  classical
  obtain ⟨a, b, c, -, -, -, hs⟩ := Finset.card_eq_three.mp (hc 0)
  have ha : a ∈ (Graph ((1, [], 5) : TreewidthInstance)).neighborFinset 0 := by
    rw [hs]
    simp
  rw [SimpleGraph.mem_neighborFinset] at ha
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at ha

private abbrev k4 (k : ℕ) : TreewidthInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], k)

private theorem k4_adj {k : ℕ} (u v : Fin 4) : (Graph (k4 k)).Adj u v ↔ u ≠ v := by
  fin_cases u <;> fin_cases v <;> simp [Graph, k4, Cslib.Complexity.Karp.edgeGraph]

-- The complete graph on four vertices is cubic, with one bag holding all four vertices.
example : treewidthCubicDec (bitEncode (k4 3)) = true := by
  simp only [treewidthCubicDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp [WellFormed], fun v => ?_⟩, ?_⟩
  · classical
    change Finset.card _ = 3
    rw [show (Graph (k4 3)).neighborFinset v = Finset.univ.erase v from Finset.ext fun w => by
      rw [SimpleGraph.mem_neighborFinset, k4_adj, Finset.mem_erase, ne_comm]
      simp]
    simp
  · apply treewidthAtMost_of_rankedBags Fin.val (fun v => Finset.univ.filter (· < v))
    · intro u
      fin_cases u <;> decide
    · intro u v huv
      rcases lt_or_gt_of_ne ((k4_adj u v).mp huv) with h | h
      · exact Or.inr (by simpa using h)
      · exact Or.inl (by simpa using h)
    · intro v
      fin_cases v
      · exact Or.inl (by decide)
      · exact Or.inr ⟨0, by decide, by decide⟩
      · exact Or.inr ⟨1, by decide, by decide⟩
      · exact Or.inr ⟨2, by decide, by decide⟩

-- A repeated edge makes the instance malformed.
example : treewidthCubicDec
    (bitEncode ((2, [(0, 1), (1, 0)], 1) : TreewidthInstance)) = false := by
  simp [treewidthCubicDec, CubicWellFormed, WellFormed]

example : treewidthCubicDec [] = false := by rfl

end CSLibExtTest.Complexity.NPComplete.TreewidthCubic
