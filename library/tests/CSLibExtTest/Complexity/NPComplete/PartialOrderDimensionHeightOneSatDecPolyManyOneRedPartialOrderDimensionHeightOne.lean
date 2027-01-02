/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartialOrderDimensionHeightOneSatDecPolyManyOneRedPartialOrderDimensionHeightOne
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the height-one dimension reduction

A single polynomial map preserves a satisfiable formula, contradictory unit clauses, and a
malformed input. The tests use the smallest allowed bound and a bound with more reserved orders.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace PartialOrderDimensionHeightOneSatDecPolyManyOneRedPartialOrderDimensionHeightOne

open Cslib.CookLevin
open MetaMathlibExt
open MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionHeightOne
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)

private theorem examples (K : ℕ) (hK : 4 ≤ K) :
    ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
      partialOrderDimensionHeightOneDec K
        (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
      partialOrderDimensionHeightOneDec K
        (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      partialOrderDimensionHeightOneDec K (f []) = false := by
  obtain ⟨f, hpoly, h⟩ := satDec_polyManyOneRed_partialOrderDimensionHeightOne K hK
  refine ⟨f, hpoly, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    simp
  · rw [← h, Bool.eq_false_iff]
    intro hsat
    obtain ⟨g, hg⟩ := (satDec_encodeCNF _).1 hsat
    have htrue := hg [(0, true)] (by simp)
    have hfalse := hg [(0, false)] (by simp)
    simp at htrue hfalse
    simp_all
  · rw [← h]
    have hnone : [] ∉ SATLang := by
      rintro ⟨φ, hφ, -⟩
      have hlen := encodeCNF_length φ
      rw [hφ, List.length_nil] at hlen
      omega
    simp [satDec, hnone]

example := examples 4 (by decide)

example := examples 6 (by decide)

end PartialOrderDimensionHeightOneSatDecPolyManyOneRedPartialOrderDimensionHeightOne
end CSLibExtTest.Complexity.NPComplete
