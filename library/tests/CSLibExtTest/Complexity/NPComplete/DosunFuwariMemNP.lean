/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DosunFuwariMemNP
import Mathlib.Tactic.FinCases

/-!
# Tests for DOSUN-FUWARI membership in NP

A vertical domino admits a balloon above an iron ball. Separating two cells of one room by a
black cell instead makes the board malformed, even though the placement rules alone still hold.
-/

namespace CSLibExtTest.Complexity.NPComplete.DosunFuwari

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DosunFuwari

private abbrev domino : DosunFuwariInstance := [[7], [7]]

private theorem domino_yes : dosunFuwariDec (bitEncode domino) = true := by
  simp only [dosunFuwariDec, bitDecode_bitEncode, decide_eq_true_eq]
  let a : Fin (rows domino) × Fin (cols domino) := (⟨0, by decide⟩, ⟨0, by decide⟩)
  let b : Fin (rows domino) × Fin (cols domino) := (⟨1, by decide⟩, ⟨0, by decide⟩)
  have ha : (roomGraph domino).Adj a b := by
    simp only [roomGraph, SimpleGraph.inf_adj, SimpleGraph.fromRel_adj, grid,
      SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
    decide
  refine ⟨⟨by decide, by decide, by simp [domino, cols], ?_⟩, {a}, {b}, ?_⟩
  · have reach : ∀ p : Fin 2 × Fin 1, (roomGraph domino).Reachable a p := by
      rintro ⟨u, v⟩
      fin_cases v
      fin_cases u
      · exact .refl _
      · exact ha.reachable
    exact fun p q _ _ => (reach p).symm.trans (reach q)
  · simp only [Finset.disjoint_singleton, Finset.mem_singleton, forall_eq]
    decide

-- The resulting verifier admits a short witness for the domino.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    ∃ w : List Bool, w.length ≤ p.eval (bitEncode domino).length ∧ V (bitEncode domino, w) := by
  obtain ⟨p, V, hV, hv⟩ := dosunFuwari_mem_NP
  exact ⟨p, V, hV, (hv _).mp domino_yes⟩

private abbrev splitRoom : DosunFuwariInstance := [[1, 0, 1]]

example : dosunFuwariDec (bitEncode splitRoom) = false := by
  simp only [dosunFuwariDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  let a : Fin (rows splitRoom) × Fin (cols splitRoom) := (⟨0, by decide⟩, ⟨0, by decide⟩)
  let b : Fin (rows splitRoom) × Fin (cols splitRoom) := (⟨0, by decide⟩, ⟨2, by decide⟩)
  have isolated : ∀ q, ¬(roomGraph splitRoom).Adj a q := by
    simp only [roomGraph, SimpleGraph.inf_adj, SimpleGraph.fromRel_adj, grid,
      SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
    decide
  obtain ⟨w⟩ := hw.2.2.2 a b (by decide) rfl
  exact isolated _ (w.adj_snd (fun he => (by decide : a ≠ b) he.eq))

example : dosunFuwariDec (bitEncode ([[0], []] : DosunFuwariInstance)) = false := by
  simp [dosunFuwariDec, bitDecode_bitEncode, WellFormed, cols]

example : dosunFuwariDec [true] = false := rfl

end CSLibExtTest.Complexity.NPComplete.DosunFuwari
