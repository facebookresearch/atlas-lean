/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FiveCellsMemNP

/-!
# FIVE CELLS verifier tests

A single column needs the full four steps between its endpoints. Appending an extra entry to
its last row leaves the same five cells in the grid graph but makes the instance malformed.
-/

namespace CSLibExtTest.Complexity.NPComplete.FiveCellsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.FiveCells
open SimpleGraph

private abbrev column : FiveCellsInstance := [[4], [3], [3], [3], [4]]

private abbrev ragged : FiveCellsInstance := [[4], [3], [3], [3], [4, 0]]

local instance columnAdj : DecidableRel (Grid column).Adj := fun _ _ =>
  decidable_of_iff' _ boxProd_adj

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    ∀ i ∈ [column, ragged], (∃ w : List Bool,
      w.length ≤ p.eval (bitEncode i).length ∧ V (bitEncode i, w) = true) ↔ i = column := by
  obtain ⟨p, V, hV, h⟩ := fiveCells_mem_NP
  refine ⟨p, V, hV, fun i hi => ?_⟩
  rw [← h (bitEncode i)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · simp only [fiveCellsDec, bitDecode_bitEncode, decide_eq_true_eq, iff_true]
    refine ⟨by unfold WellFormed; decide, fun _ => 0, ?_, ?_, ?_⟩
    · decide
    · intro _
      have he : {v : Fin (rows column) × Fin (cols column) | (0 : ℕ) = 0} = Set.univ :=
        Set.eq_univ_of_forall (fun _ => rfl)
      change ((Grid column).induce {v | (0 : ℕ) = 0}).Connected
      rw [he, (induceUnivIso (Grid column)).connected_iff]
      exact (connected_pathGraph_add_one 4).boxProd (connected_pathGraph_add_one 0)
    · simp only
      decide
  · have bad : ¬WellFormed ragged := by unfold WellFormed; decide
    have ne : ragged ≠ column := by decide
    simp [fiveCellsDec, bitDecode_bitEncode, bad, ne]

end CSLibExtTest.Complexity.NPComplete.FiveCellsMemNP
