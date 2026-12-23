/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PolarityTriangleFreeSatDecPolyManyOneRedPolarityTriangleFree
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to polarity on triangle-free graphs
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace PolarityTriangleFreeSatDecPolyManyOneRedPolarityTriangleFree

open Cslib.CookLevin MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.PolarityTriangleFree
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)

-- The same reduction handles a satisfiable clause, contradictory units and malformed input.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    polarityTriangleFreeDec (f (encodeCNF [[(0, false), (1, true)]])) = true ∧
    polarityTriangleFreeDec (f (encodeCNF [[(1, true)], [(1, false)]])) = false ∧
    polarityTriangleFreeDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_polarityTriangleFree
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hs
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hs
    have hp := hv [(1, true)] (by simp)
    have hn := hv [(1, false)] (by simp)
    simp at hp hn
    simp_all
  · rw [← h]
    have bad : [] ∉ SATLang := by
      rintro ⟨φ, he, -⟩
      have hlen := encodeCNF_length φ
      rw [he, List.length_nil] at hlen
      omega
    simp [satDec, bad]

end PolarityTriangleFreeSatDecPolyManyOneRedPolarityTriangleFree
end CSLibExtTest.Complexity.NPComplete
