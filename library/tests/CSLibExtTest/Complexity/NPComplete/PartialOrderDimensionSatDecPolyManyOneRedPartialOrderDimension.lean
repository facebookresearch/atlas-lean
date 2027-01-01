/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartialOrderDimensionSatDecPolyManyOneRedPartialOrderDimension
import CSLibExt.Computability.Complexity.DenseToBinary

/-! Test the SAT reduction on satisfiable, contradictory, and malformed inputs. -/

namespace CSLibExtTest.Complexity.NPComplete
namespace PartialOrderDimensionSatDecPolyManyOneRedPartialOrderDimension

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.PartialOrderDimension

private def satisfiable : CNF := [[(0, true), (1, true)], [(1, false)]]
private def contradictory : CNF := [[(0, true)], [(0, false)], [(1, true)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    partialOrderDimensionDec (f (encodeCNF satisfiable)) = true ∧
    partialOrderDimensionDec (f (encodeCNF contradictory)) = false ∧
    partialOrderDimensionDec (f [false, true]) = false := by
  obtain ⟨f, hp, h⟩ := satDec_polyManyOneRed_partialOrderDimension
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun i => i == 0, ?_⟩
    simp [satisfiable]
  · rw [← h, Bool.eq_false_iff]
    intro hs
    obtain ⟨a, ha⟩ := (satDec_encodeCNF _).mp hs
    have p := ha [(0, true)] (by simp [contradictory])
    have q := ha [(0, false)] (by simp [contradictory])
    simp_all
  · rw [← h]
    have hm : [false, true] ∉ SATLang := by
      rintro ⟨φ, he, -⟩
      cases φ <;> simp [encodeCNF, List.replicate_succ] at he
    simp [satDec, hm]

end PartialOrderDimensionSatDecPolyManyOneRedPartialOrderDimension
end CSLibExtTest.Complexity.NPComplete
