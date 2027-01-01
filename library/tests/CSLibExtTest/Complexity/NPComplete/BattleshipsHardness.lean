/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BattleshipsHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the SAT to BATTLESHIPS reduction -/

open MetaMathlibExt.Complexity.NPComplete.Battleships
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open Cslib.Complexity.Karp (reduceCol encodeE)

example : Cslib.Complexity.PolyManyOneRed satDec battleshipsDec :=
  satDec_polyManyOneRed_battleships

-- One and the same emitter handles an empty conjunction, an empty clause and a truncated input.
example : battleshipsDec (emit (reduceCol (encodeCNF []))) = true := by
  rw [← correct, satDec_encodeCNF]
  exact ⟨fun _ => false, by simp⟩

example : battleshipsDec (emit (reduceCol (encodeCNF [[]]))) = false := by
  rw [← correct, ← Bool.not_eq_true, satDec_encodeCNF]
  rintro ⟨v, hv⟩
  simpa using hv [] (by simp)

example : battleshipsDec (emit (reduceCol [])) = false := by
  rw [← correct]
  exact satDec_of_decodeCNF_eq_none rfl

-- Vertex tests use the two other colours; an edge test uses the same colour at both ends.
example : tests (encodeE 2 [(0, 1)]) 0 0 = false ∧ tests (encodeE 2 [(0, 1)]) 0 1 = true ∧
    tests (encodeE 2 [(0, 1)]) 3 0 = true ∧ tests (encodeE 2 [(0, 1)]) 3 3 = true ∧
    tests (encodeE 2 [(0, 1)]) 3 4 = false := by
  simp only [← Bool.not_eq_true, test_vertex _ (i := 0) (by decide),
    test_edge (i := 3) (by decide)]
  decide

-- The separator between berths is water. The first filler row is two rows past the bottom berth.
example : clear 1 (fun _ _ => true) 11 0 = true ∧ clear 1 (fun _ _ => true) 12 0 = false ∧
    clear 1 (fun _ _ => true) 13 0 = true ∧ clear 1 (fun _ _ => true) 25 1 = false ∧
    clear 1 (fun _ _ => true) 26 1 = true := by decide

#print axioms satDec_polyManyOneRed_battleships
