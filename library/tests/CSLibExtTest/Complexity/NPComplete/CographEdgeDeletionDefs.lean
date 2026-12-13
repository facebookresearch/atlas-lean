/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CographEdgeDeletionDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CographEdgeDeletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : CographEdgeDeletionInstance) :
    cographEdgeDeletionDec (bitEncode i) = true ↔ WellFormed i ∧ CographEdgeDeletionFeasible i := by
  simp [cographEdgeDeletionDec, bitDecode_bitEncode]

/-- A graph on two vertices contains no induced path on four vertices. -/
private theorem noP4_two (H : SimpleGraph (Fin 2)) : ¬ (SimpleGraph.pathGraph 4).IsIndContained H := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this

/-- The path `0 - 1 - 2 - 3` contains itself as an induced path on four vertices. -/
private theorem p4_path (H : SimpleGraph (Fin 4))
    (hH : ∀ a b, H.Adj a b ↔ (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a) :
    (SimpleGraph.pathGraph 4).IsIndContained H :=
  ⟨⟨Function.Embedding.refl _, fun {a b} => by
    simp only [Function.Embedding.refl_apply, hH, SimpleGraph.pathGraph_adj]⟩⟩

/-- The path on four vertices, as an edge list, with the bound `K`. -/
private abbrev p4 (K : ℕ) : CographEdgeDeletionInstance := (4, [(0, 1), (1, 2), (2, 3)], K)

/-- The single edge `0 - 1` is a cograph without deleting anything. -/
example :
    cographEdgeDeletionDec (bitEncode ((2, [(0, 1)], 0) : CographEdgeDeletionInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, Graph _, le_rfl, by simp, noP4_two _⟩

/-- The path on four vertices is not a cograph, and the bound `0` allows no deletion. -/
example :
    WellFormed (p4 0) ∧ cographEdgeDeletionDec (bitEncode (p4 0)) = false := by
  have hf : ¬ CographEdgeDeletionFeasible (p4 0) := by
    rintro ⟨H, hle, hK, hc⟩
    have hK' : ((Graph (p4 0)).edgeSet \ H.edgeSet).ncard ≤ 0 := hK
    have hsub : (Graph (p4 0)).edgeSet ⊆ H.edgeSet := by
      intro e he
      by_contra h
      have := (Set.ncard_pos (s := (Graph (p4 0)).edgeSet \ H.edgeSet) (Set.toFinite _)).2
        ⟨e, he, h⟩
      omega
    apply hc
    apply p4_path
    intro a b
    constructor
    · intro h
      have := hle h
      fin_cases a <;> fin_cases b <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
    · intro h
      have hG : (Graph (p4 0)).Adj a b := by
        fin_cases a <;> fin_cases b <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
      exact (SimpleGraph.mem_edgeSet _).1 (hsub ((SimpleGraph.mem_edgeSet _).2 hG))
  exact ⟨by unfold WellFormed; decide, by simp [cographEdgeDeletionDec, bitDecode_bitEncode, hf]⟩

/-- An edge listed in both orientations is malformed. -/
example :
    cographEdgeDeletionDec
        (bitEncode ((2, [(0, 1), (1, 0)], 0) : CographEdgeDeletionInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)], 0) : CographEdgeDeletionInstance) := by
    unfold WellFormed; decide
  simp [cographEdgeDeletionDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : cographEdgeDeletionDec [true] = false := by
  have h : bitDecode (α := CographEdgeDeletionInstance) [true] = none := rfl
  simp [cographEdgeDeletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.CographEdgeDeletion
