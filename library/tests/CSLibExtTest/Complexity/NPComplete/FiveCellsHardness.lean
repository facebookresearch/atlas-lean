/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FiveCellsHardness
import CSLibExt.Complexity.NPComplete.FiveCellsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction from SAT to FIVE CELLS

With membership in NP, the reduction makes FIVE CELLS NP-complete. On concrete inputs it separates
a satisfiable formula, whose image is a well-formed grid with a division into blocks, from a
contradictory formula, a formula with an empty clause and a bit string that encodes no formula.
-/

namespace CSLibExtTest.Complexity.NPComplete.FiveCellsHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.FiveCells
open Cslib.CookLevin

example : Cslib.Complexity.NPComplete fiveCellsDec :=
  .mk fiveCells_mem_NP <| .of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_fiveCells

/-- `(x₀ ∨ ¬x₁) ∧ x₁` -/
private def yes : CNF := [[(0, true), (1, false)], [(1, true)]]

/-- `(x₀ ∨ x₁) ∧ ¬x₀ ∧ ¬x₁` -/
private def no : CNF := [[(0, true), (1, true)], [(0, false)], [(1, false)]]

private theorem satDec_code (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  have h : encodeCNF φ ∈ SATLang ↔ CNFSat φ :=
    ⟨fun ⟨_, he, hs⟩ => encodeCNF_injective he ▸ hs, fun hs => ⟨φ, rfl, hs⟩⟩
  simp [satDec, h]

private theorem yes_sat : CNFSat yes := ⟨fun _ => true, by simp [yes]⟩

private theorem no_unsat : ¬ CNFSat no := by
  rintro ⟨v, hv⟩
  have h0 : v 0 = false := by simpa using hv [(0, false)] (by simp [no])
  have h1 : v 1 = false := by simpa using hv [(1, false)] (by simp [no])
  obtain ⟨x, b, hx, h⟩ := hv [(0, true), (1, true)] (by simp [no])
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

private theorem empty_clause_unsat : ¬ CNFSat [[]] := by
  rintro ⟨v, hv⟩
  simp at hv

private theorem satDec_nil : satDec [] = false := by
  have h : [] ∉ SATLang := by
    rintro ⟨φ, he, -⟩
    have hl := encodeCNF_length φ
    rw [he, List.length_nil] at hl
    omega
  simp [satDec, h]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∃ i : FiveCellsInstance, bitDecode (f (encodeCNF yes)) = some i ∧ WellFormed i ∧
      FiveCellsFeasible i) ∧
    ∀ x ∈ [encodeCNF no, encodeCNF [[]], []], fiveCellsDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_fiveCells
  refine ⟨f, hf, ?_, fun x hx => ?_⟩
  · have hy := (h _).symm.trans ((satDec_code yes).mpr yes_sat)
    unfold fiveCellsDec at hy
    split at hy
    · next i hi => exact ⟨i, hi, by simpa using hy⟩
    · exact absurd hy Bool.false_ne_true
  · rw [← h]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · simpa using mt (satDec_code no).mp no_unsat
    · simpa using mt (satDec_code [[]]).mp empty_clause_unsat
    · exact satDec_nil

end CSLibExtTest.Complexity.NPComplete.FiveCellsHardness
