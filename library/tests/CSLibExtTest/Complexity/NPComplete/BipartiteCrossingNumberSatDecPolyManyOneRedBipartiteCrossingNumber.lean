/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  CSLibExt.Complexity.NPComplete.BipartiteCrossingNumberSatDecPolyManyOneRedBipartiteCrossingNumber
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Logics.Propositional.CNF.Semantics

/-! # SAT reduction tests for bipartite crossing number

The same polynomial-time reduction sends a satisfiable CNF to an accepted drawing instance and
sends a contradictory CNF and a truncated encoding to rejected inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace BipartiteCrossingNumberSatDecPolyManyOneRedBipartiteCrossingNumber

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open Cslib.Logic.LegacyPL (cnfSat_iff_exists_satisfies)
open MetaMathlibExt.Complexity.NPComplete.BipartiteCrossingNumber

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    bipartiteCrossingNumberDec (f (encodeCNF [[(2, true)], [(3, false)]])) = true ∧
    bipartiteCrossingNumberDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    bipartiteCrossingNumberDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_bipartiteCrossingNumber
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF, cnfSat_iff_exists_satisfies]
    exact ⟨fun n => decide (n = 2), by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hsat
    rw [satDec_encodeCNF, cnfSat_iff_exists_satisfies] at hsat
    obtain ⟨a, ha⟩ := hsat
    cases hv : a 2 <;> simp [hv] at ha
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end BipartiteCrossingNumberSatDecPolyManyOneRedBipartiteCrossingNumber
end CSLibExtTest.Complexity.NPComplete
