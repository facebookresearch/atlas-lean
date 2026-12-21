/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChordalEdgeDeletionDefs
import Mathlib.Combinatorics.SimpleGraph.Copy

namespace MetaMathlibExt.Complexity.NPComplete.ChordalEdgeDeletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ChordalEdgeDeletionInstance) :
    chordalEdgeDeletionDec (bitEncode i) = true ↔ WellFormed i ∧ ChordalEdgeDeletionFeasible i := by
  simp [chordalEdgeDeletionDec, bitDecode_bitEncode]

/-- A graph on two vertices contains no induced cycle on four or more vertices. -/
private theorem chordal_two (H : SimpleGraph (Fin 2)) :
    ∀ k, 4 ≤ k → ¬ (SimpleGraph.cycleGraph k).IsIndContained H := by
  rintro k hk ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- The single edge `0 - 1` is chordal without deleting anything. -/
example :
    chordalEdgeDeletionDec (bitEncode ((2, [(0, 1)], 0) : ChordalEdgeDeletionInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, Graph _, le_rfl, by simp, chordal_two _⟩

/-- An edge listed in both orientations is malformed, although its graph is chordal. -/
example :
    ChordalEdgeDeletionFeasible ((2, [(0, 1), (1, 0)], 0) : ChordalEdgeDeletionInstance) ∧
      chordalEdgeDeletionDec
        (bitEncode ((2, [(0, 1), (1, 0)], 0) : ChordalEdgeDeletionInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)], 0) : ChordalEdgeDeletionInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨Graph _, le_rfl, by simp, chordal_two _⟩,
    by simp [chordalEdgeDeletionDec, bitDecode_bitEncode, hw]⟩

/-- A self-loop is malformed. -/
example : ¬ WellFormed ((2, [(1, 1)], 0) : ChordalEdgeDeletionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : chordalEdgeDeletionDec [true] = false := by
  have h : bitDecode (α := ChordalEdgeDeletionInstance) [true] = none := rfl
  simp [chordalEdgeDeletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChordalEdgeDeletion
