/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominoTatamiCoveringMemNP

/-!
# Noncanonical coordinates in DOMINO TATAMI COVERING

The payload `[false]` decodes to two, as does `[false, true]`. A verifier must accept a
certificate for a single domino starting at the former coordinate, but reject a list in which
these two different payloads stand for the same cell.
-/

namespace CSLibExtTest.Complexity.NPComplete.DominoTatamiCoveringMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DominoTatamiCovering

private def input (x : ℕ) : List Bool :=
  delimit (delimit [false]) ++ delimit (bitEncode (x, (0 : ℕ)))

private theorem accepted : dominoTatamiCoveringDec (input 3) = true := by
  let i : DominoTatamiCoveringInstance := [(2, 0), (3, 0)]
  have h : bitDecode (input 3) = some i := by decide
  simp only [dominoTatamiCoveringDec, h, decide_eq_true_eq]
  refine ⟨⟨by decide, ?_⟩, [((2, 0), true)], by decide, ?_⟩
  · have ha : (latticeGraph.comap i.get).Adj 0 1 := by
      rw [SimpleGraph.comap_adj, latticeGraph, SimpleGraph.boxProd_adj]
      exact Or.inl ⟨SimpleGraph.hasse_adj.mpr (.inl (Nat.covBy_iff_add_one_eq.mpr rfl)), rfl⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun w => ?_⟩
    change Fin 2 at w
    fin_cases w
    · rfl
    · exact ha.reachable
  · intro p hblock
    have hn := hblock (p.1, p.2 + 1) (by simp [blockCells])
    simp [i] at hn

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w, List.length w ≤ p.eval (input 3).length ∧ R (input 3, w) = true) ∧
    ¬ ∃ w, List.length w ≤ p.eval (input 2).length ∧ R (input 2, w) = true := by
  obtain ⟨p, R, hR, h⟩ := dominoTatamiCovering_mem_NP
  refine ⟨p, R, hR, (h _).mp accepted, ?_⟩
  rw [← h]
  have hd : bitDecode (α := DominoTatamiCoveringInstance) (input 2) =
      some [(2, 0), (2, 0)] := by decide
  simp [dominoTatamiCoveringDec, hd, WellFormed]

end CSLibExtTest.Complexity.NPComplete.DominoTatamiCoveringMemNP
