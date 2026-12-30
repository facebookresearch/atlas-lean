/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BOneCPGRecognitionHardness
import CSLibExt.Complexity.NPComplete.BOneCPGRecognition.EndSearch
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction from SAT to B₁-CPG GRAPH RECOGNITION

The instance map on the empty formula, a satisfiable formula and an unsatisfiable one, the size of
a small graph, and accepting and rejecting cases of the Boolean tests that the proof uses.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition

open BitstringEncoding Reduction
open Cslib.Complexity Cslib.Complexity.DenseSAT

example : PolyManyOneRed Cslib.CookLevin.satDec bOneCPGRecognitionDec :=
  satDec_polyManyOneRed_bOneCPGRecognition

example : NPHard bOneCPGRecognitionDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_bOneCPGRecognition

/-! ### The instance map -/

private theorem reduceDense_encodeCNF (φ : CNF) :
    bOneCPGRecognitionDec (reduceDense (encodeCNF φ)) = true ↔ ∃ a, cnfSat φ a := by
  classical
  rw [← reduceDense_correct, denseSatDec, decide_eq_true_iff, SAT, decodeCNF_encodeCNF]

-- The empty formula is sent to a graph without edges.
example : reduceDense [] = bitEncode ((154, []) : BOneCPGRecognitionInstance) := rfl

example : bOneCPGRecognitionDec (reduceDense (encodeCNF [])) = true :=
  (reduceDense_encodeCNF []).mpr ⟨[], fun _ hc => absurd hc List.not_mem_nil⟩

-- `x₀` is satisfiable, and `x₀ ∧ ¬x₀` is not.
example : bOneCPGRecognitionDec (reduceDense (encodeCNF [[some true]])) = true :=
  (reduceDense_encodeCNF _).mpr
    ⟨[true], fun _ hc => List.mem_singleton.mp hc ▸ ⟨0, true, rfl, rfl⟩⟩

example : bOneCPGRecognitionDec (reduceDense (encodeCNF [[some true], [some false]])) = false := by
  rw [← Bool.not_eq_true, reduceDense_encodeCNF]
  rintro ⟨a, ha⟩
  obtain ⟨i, b, h1, h2⟩ := ha [some true] (by simp)
  obtain ⟨j, c, h3, h4⟩ := ha [some false] (by simp)
  simp only [List.getElem?_singleton, Option.ite_none_right_eq_some, Option.some.injEq] at h1 h3
  rw [h1.1, ← h1.2] at h2
  rw [h3.1, ← h3.2, h2] at h4
  exact absurd h4 (by decide)

-- One clause over one variable gives two columns of four cells with `77` vertices each. The tile of
-- a literal outside the clause has one edge more.
example : (cellInstance 1 1 fun _ _ => true).1 = 616 := rfl
example : (cellInstance 1 1 fun _ _ => true).2.length = 630 := by decide +kernel
example : (cellInstance 1 1 fun _ c => c == 0).2.length = 631 := by decide +kernel

/-! ### The Boolean tests -/

-- An end of the second path lies on the first one.
example : meets ((0, 1), (2, 1), (2, 1)) ((1, 1), (1, 3), (1, 3)) = true ∧
    fine ((0, 1), (2, 1), (2, 1)) ((1, 1), (1, 3), (1, 3)) = true := by
  decide

-- The paths cross.
example : meets ((0, 1), (2, 1), (2, 1)) ((1, 0), (1, 2), (1, 2)) = true ∧
    fine ((0, 1), (2, 1), (2, 1)) ((1, 0), (1, 2), (1, 2)) = false := by
  decide

-- The paths are disjoint.
example : meets ((0, 0), (1, 0), (1, 1)) ((0, 2), (0, 3), (1, 3)) = false ∧
    fine ((0, 0), (1, 0), (1, 1)) ((0, 2), (0, 3), (1, 3)) = true := by
  decide

-- The drawing of a tile with a chosen literal needs the literal to belong to the clause.
example : drawingFine (.tile true) (tileDrawing true .here true) = true ∧
    drawingFine (.tile false) (tileDrawing true .here true) = false := by
  decide +kernel

-- One end covers a single edge, and without ends the edge cannot be covered.
example : refute 2 (optionTable 2 (fun i j => i + j == 1) [(0, 1)]) 0 1 0 = false ∧
    refute 2 (optionTable 2 (fun i j => i + j == 1) [(0, 1)]) 0 0 0 = true := by
  decide

end MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition
