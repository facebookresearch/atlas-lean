/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DirectedPathCoverHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction from SAT to DIRECTED PATH COVER

Checks the exact reduction statement and its `Cslib.CookLevin.PolyManyOneRed` alias, the
NP-hardness transfer from SAT to `directedPathCoverDec`, acceptance and rejection preservation
on satisfiable, unsatisfiable, empty, and undecodable SAT bitstrings, and degenerate `n = 0`
and `K = 0` boundary cases of `directedPathCoverDec`.
-/

namespace CSLibExtTest.Complexity.NPComplete.DirectedPathCoverHardness

open MetaMathlibExt.Complexity.NPComplete.DirectedPathCover
open MetaMathlibExt.BitstringEncoding
open Cslib.CookLevin

/-- The exact theorem statement. -/
example : Cslib.Complexity.PolyManyOneRed satDec directedPathCoverDec :=
  satDec_polyManyOneRed_directedPathCover

/-- The same statement under the `Cslib.CookLevin` alias. -/
example : Cslib.CookLevin.PolyManyOneRed satDec directedPathCoverDec :=
  satDec_polyManyOneRed_directedPathCover

/-- Every language in NP reduces to DIRECTED PATH COVER via SAT. -/
example : Cslib.Complexity.NPHard directedPathCoverDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_directedPathCover

/-- Concrete satisfiable and unsatisfiable CNF formulas. -/
private def satFormula : CNF := [[(0, true), (1, false)], [(0, false), (1, true)]]

private def unsatFormula : CNF := [[(0, true)], [(0, false)]]

private theorem satFormula_sat : CNFSat satFormula := by
  refine ⟨fun _ => true, ?_⟩
  intro c hc
  simp only [satFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨0, true, by simp, rfl⟩
  · exact ⟨1, true, by simp, rfl⟩

private theorem unsatFormula_unsat : ¬ CNFSat unsatFormula := by
  rintro ⟨v, hv⟩
  have ht := hv [(0, true)] (by simp [unsatFormula])
  have hf := hv [(0, false)] (by simp [unsatFormula])
  simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, ht⟩ := ht
  obtain ⟨_, _, ⟨rfl, rfl⟩, hf⟩ := hf
  simp_all

/-- The reduction preserves acceptance on a satisfiable formula, the empty formula, an
unsatisfiable formula, and an undecodable bitstring. -/
example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      directedPathCoverDec (f (encodeCNF satFormula)) = true ∧
      directedPathCoverDec (f (encodeCNF [])) = true ∧
      directedPathCoverDec (f (encodeCNF unsatFormula)) = false ∧
      directedPathCoverDec (f []) = false := by
  classical
  obtain ⟨f, hf, hcorr⟩ := satDec_polyManyOneRed_directedPathCover
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← hcorr]
    have hx : encodeCNF satFormula ∈ SATLang := ⟨satFormula, rfl, satFormula_sat⟩
    simp [satDec, hx]
  · rw [← hcorr]
    have hx : encodeCNF [] ∈ SATLang := ⟨[], rfl, ⟨fun _ => false, by simp⟩⟩
    simp [satDec, hx]
  · rw [← hcorr]
    have hx : ¬ IsSATEncoded (encodeCNF unsatFormula) := by
      rintro ⟨φ, he, hφ⟩
      exact unsatFormula_unsat (encodeCNF_injective he ▸ hφ)
    simp [satDec, SATLang, hx]
  · rw [← hcorr]
    have hx : ¬ IsSATEncoded [] := by
      rintro ⟨φ, he, _⟩
      have hd := decodeCNF_encodeCNF φ
      rw [he] at hd
      simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
    simp [satDec, SATLang, hx]

/-- Boundary case: zero vertices and `K = 0` is accepted with the empty path cover. -/
example : directedPathCoverDec (bitEncode ((0, [], 0) : DirectedPathCoverInstance)) = true := by
  classical
  have hwf : WellFormed ((0, [], 0) : DirectedPathCoverInstance) := by unfold WellFormed; decide
  have hfeas : DirectedPathCoverFeasible ((0, [], 0) : DirectedPathCoverInstance) :=
    ⟨[], by simp, by simp, fun v hv => by omega⟩
  simp [directedPathCoverDec, bitDecode_bitEncode, hwf, hfeas]

/-- Boundary case: one vertex and `K = 0` is rejected. -/
example : directedPathCoverDec (bitEncode ((1, [], 0) : DirectedPathCoverInstance)) = false := by
  classical
  have hinfeas : ¬ DirectedPathCoverFeasible ((1, [], 0) : DirectedPathCoverInstance) := by
    rintro ⟨paths, hlen, -, hcov⟩
    obtain ⟨p, hp, -⟩ := hcov 0 (by omega)
    have hnil : paths = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    simp [hnil] at hp
  simp [directedPathCoverDec, bitDecode_bitEncode, hinfeas]

end CSLibExtTest.Complexity.NPComplete.DirectedPathCoverHardness
