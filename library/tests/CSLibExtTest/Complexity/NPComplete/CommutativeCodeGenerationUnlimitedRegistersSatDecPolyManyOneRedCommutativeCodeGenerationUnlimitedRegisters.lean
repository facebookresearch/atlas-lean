/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegistersSatDecPolyManyOneRedCommutativeCodeGenerationUnlimitedRegisters

/-! # Tests for the SAT reduction to commutative code generation -/

namespace CSLibExtTest.Complexity.NPComplete
namespace CommutativeCodeGenerationUnlimitedRegistersSatDecPolyManyOneRedCommutativeCodeGenerationUnlimitedRegisters

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)
open MetaMathlibExt.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegisters

private def satisfiable : CNF := [[(0, false), (1, true)], [(0, true)]]

private def contradictory : CNF := [[(0, false)], [(0, true)]]

private theorem sat_spec (w : List Bool) : satDec w = true ↔ IsSATEncoded w := by
  classical
  change (if w ∈ SATLang then true else false) = true ↔ w ∈ SATLang
  by_cases h : w ∈ SATLang <;> simp [h]

example : ∃ reduce : List Bool → List Bool,
    commutativeCodeGenerationUnlimitedRegistersDec (reduce (encodeCNF satisfiable)) = true ∧
      commutativeCodeGenerationUnlimitedRegistersDec (reduce (encodeCNF contradictory)) = false ∧
      commutativeCodeGenerationUnlimitedRegistersDec (reduce [true, true]) = false := by
  obtain ⟨reduce, -, h⟩ := satDec_polyManyOneRed_commutativeCodeGenerationUnlimitedRegisters
  refine ⟨reduce, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro c hc
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨1, true, by simp, rfl⟩
    · exact ⟨0, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨assignment, ha⟩
    have hfalse := ha _ (by simp [contradictory] : [(0, false)] ∈ contradictory)
    have htrue := ha _ (by simp [contradictory] : [(0, true)] ∈ contradictory)
    obtain ⟨x, b, hx, he⟩ := hfalse
    obtain ⟨y, d, hy, hf⟩ := htrue
    cases List.mem_singleton.mp hx
    cases List.mem_singleton.mp hy
    exact Bool.false_ne_true (he.symm.trans hf)
  · rw [← h, Bool.eq_false_iff, ne_eq, sat_spec]
    rintro ⟨φ, hφ, -⟩
    have hd := decodeCNF_encodeCNF φ
    rw [hφ] at hd
    cases hd

end CommutativeCodeGenerationUnlimitedRegistersSatDecPolyManyOneRedCommutativeCodeGenerationUnlimitedRegisters
end CSLibExtTest.Complexity.NPComplete
