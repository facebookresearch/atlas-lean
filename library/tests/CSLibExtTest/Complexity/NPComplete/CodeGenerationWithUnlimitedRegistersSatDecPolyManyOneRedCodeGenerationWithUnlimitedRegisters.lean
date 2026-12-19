/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CodeGenerationWithUnlimitedRegistersSatDecPolyManyOneRedCodeGenerationWithUnlimitedRegisters

/-!
# Tests for the reduction from SAT to code generation with unlimited registers
-/

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithUnlimitedRegisters

open Cslib.Complexity Cslib.CookLevin Cslib.Logic.LegacyPL

private theorem satDec_encode_eq_true (φ : CNF) :
    satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  classical
  have h : IsSATEncoded (encodeCNF φ) ↔ CNFSat φ := by
    constructor
    · rintro ⟨ψ, h, hs⟩
      exact encodeCNF_injective h ▸ hs
    · exact fun hs => ⟨φ, rfl, hs⟩
  change (if IsSATEncoded (encodeCNF φ) then true else false) = true ↔ CNFSat φ
  rw [← h]
  by_cases hs : IsSATEncoded (encodeCNF φ) <;> simp [hs]

example : ∃ reduce : List Bool → List Bool, IsPolyTime reduce ∧
    codeGenerationWithUnlimitedRegistersDec (reduce (encodeCNF [[(2, true), (3, false)],
      [(2, false)]])) = true ∧
    codeGenerationWithUnlimitedRegistersDec (reduce (encodeCNF [[(2, true)], [(2, false)]])) =
      false ∧ codeGenerationWithUnlimitedRegistersDec (reduce [true]) = false := by
  obtain ⟨reduce, htime, hcorrect⟩ := satDec_polyManyOneRed_codeGenerationWithUnlimitedRegisters
  have hsat : CNFSat [[(2, true), (3, false)], [(2, false)]] := by
    refine ⟨fun _ => false, fun C h => ?_⟩
    have he : C = [(2, true), (3, false)] ∨ C = [(2, false)] := by simpa using h
    rcases he with rfl | rfl
    · exact ⟨3, false, by simp, rfl⟩
    · exact ⟨2, false, by simp, rfl⟩
  have hunsat : ¬ CNFSat [[(2, true)], [(2, false)]] := by
    rintro ⟨v, hv⟩
    obtain ⟨x, a, hxa, hva⟩ := hv [(2, true)] (by simp)
    obtain ⟨y, b, hyb, hvb⟩ := hv [(2, false)] (by simp)
    have hx : x = 2 ∧ a = true := Prod.mk.inj (List.mem_singleton.mp hxa)
    have hy : y = 2 ∧ b = false := Prod.mk.inj (List.mem_singleton.mp hyb)
    rw [hx.1, hx.2] at hva
    rw [hy.1, hy.2] at hvb
    exact Bool.noConfusion (hva.symm.trans hvb)
  refine ⟨reduce, htime, ?_, ?_, ?_⟩
  · rw [← hcorrect, satDec_encode_eq_true]
    exact hsat
  · rw [← hcorrect]
    exact Bool.eq_false_iff.mpr fun h => hunsat ((satDec_encode_eq_true _).mp h)
  · rw [← hcorrect]
    have hbad : ¬ IsSATEncoded [true] := by
      rintro ⟨φ, hφ, _⟩
      have h : decodeCNF [true] = none := rfl
      rw [← hφ, decodeCNF_encodeCNF] at h
      contradiction
    simp [satDec, SATLang, hbad]

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithUnlimitedRegisters
