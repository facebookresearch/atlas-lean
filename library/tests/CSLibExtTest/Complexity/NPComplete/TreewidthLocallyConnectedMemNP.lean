/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TreewidthLocallyConnectedMemNP
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import Mathlib.Tactic.FinCases

/-! # Boundary cases for TREEWIDTH on locally connected graphs -/

namespace CSLibExtTest.Complexity.NPComplete.TreewidthLocallyConnected

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Treewidth
open MetaMathlibExt.Complexity.NPComplete.TreewidthLocallyConnected

example : treewidthLocallyConnectedDec ∈ Cslib.Complexity.NP := treewidthLocallyConnected_mem_NP

-- The tree still needs a node even when there are no vertex rows.
example : treewidthLocallyConnectedDec (bitEncode ((0, [], 0) : TreewidthInstance)) = true := by
  simp only [treewidthLocallyConnectedDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp [WellFormed], fun v => Fin.elim0 v⟩, ?_⟩
  exact treewidthAtMost_of_rankedBags (fun _ => 0) (fun _ => ∅) (fun v => Fin.elim0 v)
    (fun v => Fin.elim0 v) (fun v => Fin.elim0 v)

-- An isolated vertex has empty open neighbourhood, which is not connected.
example : treewidthLocallyConnectedDec (bitEncode ((1, [], 0) : TreewidthInstance)) = false := by
  simp only [treewidthLocallyConnectedDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, hc⟩, -⟩
  obtain ⟨v, hv⟩ := (hc 0).nonempty
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hv

private abbrev edge (k : ℕ) : TreewidthInstance := (2, [(0, 1)], k)

-- The row of 1 attaches to the row of 0.
example : treewidthLocallyConnectedDec (bitEncode (edge 1)) = true := by
  simp only [treewidthLocallyConnectedDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp [WellFormed], ?_⟩, ?_⟩
  · intro u
    have h (v : Fin 2) : v ∈ (Graph (edge 1)).neighborSet u ↔ v ≠ u := by
      change (Graph (edge 1)).Adj u v ↔ _
      fin_cases u <;> fin_cases v <;> simp [Graph, edge, Cslib.Complexity.Karp.edgeGraph]
    have : Nonempty ((Graph (edge 1)).neighborSet u) := by
      fin_cases u
      · exact ⟨⟨1, (h 1).mpr (by decide)⟩⟩
      · exact ⟨⟨0, (h 0).mpr (by decide)⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha := (h a.val).mp a.property
    have hb := (h b.val).mp b.property
    have uniq (u a b : Fin 2) (ha : a ≠ u) (hb : b ≠ u) : a = b := by omega
    have e : a = b := Subtype.ext (uniq u _ _ ha hb)
    rw [e]
  · let B : Fin 2 → Finset (Fin 2) := fun v => if v = 0 then ∅ else {0}
    apply treewidthAtMost_of_rankedBags Fin.val B
    · intro u
      fin_cases u <;> decide
    · intro u v
      fin_cases u <;> fin_cases v <;> simp [B, Graph, edge, Cslib.Complexity.Karp.edgeGraph]
    · intro u
      fin_cases u
      · exact Or.inl rfl
      · exact Or.inr ⟨0, by decide, by decide⟩

example : treewidthLocallyConnectedDec (bitEncode (edge 0)) = false := by
  simp only [treewidthLocallyConnectedDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, hf⟩
  obtain ⟨_, B, -, hw, he, -⟩ := TreewidthAtMost.rankedBags hf
  have hempty (v) : B v = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hw v))
  have := he 0 1 (by simp [Graph, edge, Cslib.Complexity.Karp.edgeGraph])
  simp [hempty] at this

example : treewidthLocallyConnectedDec
    (bitEncode ((2, [(0, 1), (1, 0)], 1) : TreewidthInstance)) = false := by
  simp [treewidthLocallyConnectedDec, LocallyConnectedWellFormed, WellFormed]

example : treewidthLocallyConnectedDec [] = false := by rfl

end CSLibExtTest.Complexity.NPComplete.TreewidthLocallyConnected
