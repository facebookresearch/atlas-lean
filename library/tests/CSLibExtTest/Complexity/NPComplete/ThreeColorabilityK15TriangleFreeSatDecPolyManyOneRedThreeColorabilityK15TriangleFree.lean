/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityK15TriangleFreeSatDecPolyManyOneRedThreeColorabilityK15TriangleFree
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK15TriangleFree

open Cslib.CookLevin

-- One reduction must handle a repeated literal, contradictory units and a missing length prefix.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    threeColorabilityK15TriangleFreeDec (f (encodeCNF [[(0, true), (0, true)]])) = true ∧
    threeColorabilityK15TriangleFreeDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    threeColorabilityK15TriangleFreeDec (f []) = false := by
  obtain ⟨f, hp, h⟩ := satDec_polyManyOneRed_threeColorabilityK15TriangleFree
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← h, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hs
    obtain ⟨v, hv⟩ := (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mp hs
    have p := hv [(0, true)] (by simp)
    have q := hv [(0, false)] (by simp)
    simp at p q
    simp_all
  · rw [← h]
    have bad : [] ∉ SATLang := by
      rintro ⟨φ, he, -⟩
      have := encodeCNF_length φ
      rw [he, List.length_nil] at this
      omega
    simp [satDec, bad]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK15TriangleFree
