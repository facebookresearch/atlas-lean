/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
CSLibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2SatDecPolyManyOneRedAlgebraicEquationsOverGF2
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to equations over GF[2]

The same polynomial-time map sends a satisfiable formula to a yes-instance, and a
contradictory formula and a truncated encoding to no-instances.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace AlgebraicEquationsOverGF2SatDecPolyManyOneRedAlgebraicEquationsOverGF2

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    algebraicEquationsOverGF2Dec (f (encodeCNF [[(1, true), (2, false)], [(2, true)]])) = true ∧
    algebraicEquationsOverGF2Dec (f (encodeCNF [[(1, true)], [(1, false)]])) = false ∧
    algebraicEquationsOverGF2Dec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_algebraicEquationsOverGF2
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨1, true, by simp, rfl⟩
    · exact ⟨2, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨σ, hσ⟩
    obtain ⟨i, b, hi, htrue⟩ := hσ [(1, true)] (by simp)
    obtain ⟨j, c, hj, hfalse⟩ := hσ [(1, false)] (by simp)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hi)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hj)
    cases htrue.symm.trans hfalse
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end AlgebraicEquationsOverGF2SatDecPolyManyOneRedAlgebraicEquationsOverGF2
end CSLibExtTest.Complexity.NPComplete
