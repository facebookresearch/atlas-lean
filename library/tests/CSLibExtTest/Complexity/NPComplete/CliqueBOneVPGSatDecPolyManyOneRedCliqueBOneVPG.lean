/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CliqueBOneVPGSatDecPolyManyOneRedCliqueBOneVPG
import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete.CliqueBOneVPGSatDecPolyManyOneRedCliqueBOneVPG

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.CliqueBOneVPG

-- The same reduction accepts two consistent unit clauses and rejects two contradictory ones.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    cliqueBOneVPGDec (f (encodeCNF [[(0, true)], [(1, true)]])) = true ∧
    cliqueBOneVPGDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    cliqueBOneVPGDec (f []) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_cliqueBOneVPG
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← hf, satDec_encodeCNF]
    refine ⟨fun _ => true, fun C hC => ?_⟩
    simp at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← hf, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hx, htrue⟩ := hv [(0, true)] (by simp)
    obtain ⟨y, c, hy, hfalse⟩ := hv [(0, false)] (by simp)
    simp at hx hy
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl⟩ := hy
    simp [htrue] at hfalse
  · rw [← hf]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.CliqueBOneVPGSatDecPolyManyOneRedCliqueBOneVPG
