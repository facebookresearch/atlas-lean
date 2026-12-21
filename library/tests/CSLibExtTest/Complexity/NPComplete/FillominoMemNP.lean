/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FillominoMemNP
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# FILLOMINO membership tests

One polynomial-time verifier must handle a vertical domino next to a singleton, an oversized
clue on a one-cell board, ragged rows and an incomplete frame.
-/

namespace CSLibExtTest.Complexity.NPComplete.FillominoMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Fillomino

private abbrev column : FillominoInstance := [[1], [2], [2]]

private theorem column_yes : fillominoDec (bitEncode column) = true := by
  let gridAdj : DecidableRel (Grid column).Adj := fun _ _ =>
    decidable_of_iff' _ SimpleGraph.boxProd_adj
  simp only [fillominoDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, cell column, cell column, fun _ _ => rfl, ?_, ?_,
    fun _ _ _ h => h⟩ <;> decide

private theorem oversized_no : fillominoDec (bitEncode ([[2]] : FillominoInstance)) = false := by
  simp only [fillominoDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, f, b, keep, -, area, -⟩
  let x : Cell [[2]] := (⟨0, by decide⟩, ⟨0, by decide⟩)
  have h : f x = 2 := keep x (by decide)
  rw [area] at h
  have hle := Finset.card_filter_le Finset.univ (fun y => b y = b x)
  rw [h] at hle
  exact absurd hle (by decide)

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w, w.length ≤ p.eval (bitEncode column).length ∧ V (bitEncode column, w) = true) ∧
    ∀ x ∈ [bitEncode ([[2]] : FillominoInstance),
      bitEncode ([[0], []] : FillominoInstance), [true]],
      ∀ w : List Bool, w.length ≤ p.eval x.length → V (x, w) = false := by
  obtain ⟨p, V, hV, spec⟩ := fillomino_mem_NP
  refine ⟨p, V, hV, (spec _).mp column_yes, fun x hx w hw => ?_⟩
  have no : fillominoDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact oversized_no
    · simp [fillominoDec, bitDecode_bitEncode, WellFormed, cols]
    · rfl
  exact Bool.eq_false_iff.mpr fun h => Bool.false_ne_true (no.symm.trans
    ((spec x).mpr ⟨w, hw, h⟩))

end CSLibExtTest.Complexity.NPComplete.FillominoMemNP
