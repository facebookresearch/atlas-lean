/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TreewidthTreewidthMemNP
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import Mathlib.Tactic.FinCases

/-! # Tests for TREEWIDTH belonging to NP -/

namespace CSLibExtTest.Complexity.NPComplete.TreewidthTreewidthMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Treewidth

example : treewidthDec ∈ Cslib.Complexity.NP := treewidth_mem_NP

-- The empty graph still has a decomposition: a single empty bag.
example : treewidthDec (bitEncode ((0, [], 0) : TreewidthInstance)) = true := by
  simp only [treewidthDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], ?_⟩
  exact treewidthAtMost_of_rankedBags (fun _ => 0) (fun _ => ∅) (fun v => Fin.elim0 v)
    (fun v => Fin.elim0 v) (fun v => Fin.elim0 v)

-- Many isolated vertices: a binary vertex count with no edges is a yes-instance at width `0`.
example : treewidthDec (bitEncode ((1000, [], 0) : TreewidthInstance)) = true := by
  simp only [treewidthDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], ?_⟩
  refine treewidthAtMost_of_rankedBags (fun _ => 0) (fun _ => ∅) (fun _ => by simp) ?_
    (fun _ => Or.inl rfl)
  intro u v h
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

private abbrev edge (k : ℕ) : TreewidthInstance := (2, [(0, 1)], k)

-- One edge has treewidth `1`: the bag of vertex 1 also holds vertex 0.
example : treewidthDec (bitEncode (edge 1)) = true := by
  simp only [treewidthDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], ?_⟩
  let B : Fin 2 → Finset (Fin 2) := fun v => if v = 0 then ∅ else {0}
  apply treewidthAtMost_of_rankedBags Fin.val B
  · intro u
    fin_cases u <;> decide
  · intro u v
    fin_cases u <;> fin_cases v <;> simp [B, Graph, edge, Cslib.Complexity.Karp.edgeGraph]
  · intro u
    fin_cases u
    · exact Or.inl rfl
    · exact Or.inr ⟨0, by decide, by decide⟩

-- One edge does not have treewidth `0`: every bag has a single vertex.
example : treewidthDec (bitEncode (edge 0)) = false := by
  simp only [treewidthDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, hf⟩
  obtain ⟨_, B, -, hw, he, -⟩ := TreewidthAtMost.rankedBags hf
  have hempty (v) : B v = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hw v))
  have := he 0 1 (by simp [Graph, edge, Cslib.Complexity.Karp.edgeGraph])
  simp [hempty] at this

-- An edge listed in both orientations is malformed.
example : treewidthDec (bitEncode ((2, [(0, 1), (1, 0)], 1) : TreewidthInstance)) = false := by
  simp [treewidthDec, WellFormed]

-- An endpoint out of range is malformed.
example : treewidthDec (bitEncode ((1, [(0, 1)], 5) : TreewidthInstance)) = false := by
  simp [treewidthDec, WellFormed]

-- The empty bit string decodes to no instance.
example : treewidthDec [] = false := by rfl

end CSLibExtTest.Complexity.NPComplete.TreewidthTreewidthMemNP
