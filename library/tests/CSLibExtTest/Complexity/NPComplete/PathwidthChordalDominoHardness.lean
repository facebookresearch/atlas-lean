/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PathwidthChordalDominoHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Logics.Propositional.CNF.Semantics

/-!
# Tests for pathwidth of chordal dominoes
-/

namespace CSLibExtTest.Complexity.NPComplete.PathwidthChordalDomino

open Cslib.CookLevin Cslib.Logic.LegacyPL
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalDomino

/-- The same polynomial map distinguishes an empty conjunction from a conjunction with an
empty clause and rejects a truncated encoding. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    pathwidthChordalDominoDec (f (encodeCNF [])) = true ∧
    pathwidthChordalDominoDec (f (encodeCNF [[]])) = false ∧
    pathwidthChordalDominoDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_pathwidthChordalDomino
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF, cnfSat_iff_exists_satisfies]
    exact ⟨fun _ => false, by simp [CNF.Satisfies]⟩
  · rw [← h, Bool.eq_false_iff]
    intro hsat
    rw [satDec_encodeCNF, cnfSat_iff_exists_satisfies] at hsat
    simp [CNF.Satisfies, CNFClause.Satisfies] at hsat
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

/-- A zero width bound is malformed even on a single isolated vertex. -/
example : pathwidthChordalDominoDec (MetaMathlibExt.BitstringEncoding.bitEncode
    ((1, [], 0) : ℕ × List (ℕ × ℕ) × ℕ)) = false := by
  simp [pathwidthChordalDominoDec, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs.WellFormed,
    MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]

end CSLibExtTest.Complexity.NPComplete.PathwidthChordalDomino
