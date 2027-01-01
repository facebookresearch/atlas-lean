/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import
  CSLibExt.Complexity.NPComplete.ThreeColorabilityB0CPGSatDecPolyManyOneRedThreeColorabilityB0CPG
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to B₀-CPG 3-colorability

The same reduction accepts a satisfiable pair of clauses and rejects contradictory units
and an empty bit string.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace ThreeColorabilityB0CPGSatDecPolyManyOneRedThreeColorabilityB0CPG

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityB0CPG

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    threeColorabilityB0CPGDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    threeColorabilityB0CPGDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    threeColorabilityB0CPGDec (f []) = false := by
  obtain ⟨f, hf, eq⟩ := satDec_polyManyOneRed_threeColorabilityB0CPG
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← eq, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← eq, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp h
    have hpos := hv [(0, true)] (by simp)
    have hneg := hv [(0, false)] (by simp)
    simp at hpos hneg
    simp_all
  · rw [← eq]
    have hbad : [] ∉ SATLang := by
      rintro ⟨φ, he, -⟩
      have h := encodeCNF_length φ
      rw [he, List.length_nil] at h
      omega
    simp [satDec, hbad]

end ThreeColorabilityB0CPGSatDecPolyManyOneRedThreeColorabilityB0CPG
end CSLibExtTest.Complexity.NPComplete
