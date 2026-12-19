/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimesHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for the SAT reduction to `F2|p_ij=1;t_i;r_i|∑ C_i`

Checks the exported reduction theorem against satisfiable, unsatisfiable, and malformed SAT inputs,
verifies the implied ordinary NP-hardness of `unitFlowShopTransportationDelaysReleaseTimesDec`, and
checks the total-completion-time objective directly against makespan on two zero-release, zero-delay
jobs (minimum `∑ C_j = 5`, whereas minimum makespan is `3`).

Direct checks of the internal concrete reduction's emitted job lists and bounds live in
`CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimesHardness`.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimesHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimes
open Cslib.CookLevin

private def satFormula : CNF := [[(0, true), (1, false)], [(0, false), (1, true)]]

private def unsatFormula : CNF := [[(0, true)], [(0, false)]]

private theorem satFormula_sat : CNFSat satFormula := by
  refine ⟨fun _ => true, fun c hc => ?_⟩
  simp only [satFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨0, true, by simp, rfl⟩
  · exact ⟨1, true, by simp, rfl⟩

private theorem unsatFormula_unsat : ¬ CNFSat unsatFormula := by
  rintro ⟨v, hv⟩
  obtain ⟨_, _, h1, ht⟩ := hv [(0, true)] (by simp [unsatFormula])
  obtain ⟨_, _, h2, hf⟩ := hv [(0, false)] (by simp [unsatFormula])
  simp only [List.mem_singleton, Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
  simp_all

example : Cslib.Complexity.NPHard unitFlowShopTransportationDelaysReleaseTimesDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_unitFlowShopTransportationDelaysReleaseTimes

example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      unitFlowShopTransportationDelaysReleaseTimesDec (f (encodeCNF satFormula)) = true ∧
      unitFlowShopTransportationDelaysReleaseTimesDec (f (encodeCNF unsatFormula)) = false ∧
      unitFlowShopTransportationDelaysReleaseTimesDec (f []) = false := by
  classical
  obtain ⟨f, hf, hred⟩ := satDec_polyManyOneRed_unitFlowShopTransportationDelaysReleaseTimes
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hred]
    have hx : encodeCNF satFormula ∈ SATLang := ⟨satFormula, rfl, satFormula_sat⟩
    simp only [satDec, ite_eq_left hx]
  · rw [← hred]
    have hnot : ¬ IsSATEncoded (encodeCNF unsatFormula) := by
      rintro ⟨φ, he, hφ⟩
      exact unsatFormula_unsat (encodeCNF_injective he ▸ hφ)
    simp [satDec, SATLang, hnot]
  · rw [← hred]
    have hnot : ¬ IsSATEncoded [] := by
      rintro ⟨φ, he, _⟩
      have hd := decodeCNF_encodeCNF φ
      rw [he] at hd
      simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
    simp [satDec, SATLang, hnot]

-- Distinguish total completion time `∑ C_j` from makespan `C_max`: two distinct jobs with release
-- date `0` and delay `0` have minimum makespan `3` (`C_0 = 2, C_1 = 3`), but minimum total
-- completion time `5` (`K = 5` is accepted; `K = 4` and makespan `K = 3` are rejected).
private abbrev twoZero (K : ℕ) : UnitFlowShopTransportationDelaysReleaseTimesInstance :=
  ([(0, 0), (0, 0)], K)

private theorem twoZero_five :
    UnitFlowShopTransportationDelaysReleaseTimesFeasible (twoZero 5) := by
  refine ⟨fun m j => m.1 + j.1, ?_, by unfold releaseDate; decide, by decide⟩
  refine ⟨fun m => ⟨fun a b hab => Fin.ext (by dsimp only at hab; omega),
    fun a b hlt => by dsimp only at hlt ⊢; omega⟩, ?_⟩
  unfold delay
  decide

private theorem twoZero_le_four_infeasible {K : ℕ} (hK : K ≤ 4) :
    ¬ UnitFlowShopTransportationDelaysReleaseTimesFeasible (twoZero K) := by
  rintro ⟨σ, ⟨hM, hlag⟩, -, hsum⟩
  have h0 : σ 0 (0 : Fin 2) + 1 + 0 ≤ σ 1 (0 : Fin 2) := hlag (0 : Fin 2)
  have h1 : σ 0 (1 : Fin 2) + 1 + 0 ≤ σ 1 (1 : Fin 2) := hlag (1 : Fin 2)
  have hne : σ 1 (0 : Fin 2) ≠ σ 1 (1 : Fin 2) := fun heq => by
    have := (hM 1).1 heq
    simp at this
  change ∑ j : Fin 2, (σ 1 j + 1) ≤ K at hsum
  rw [Fin.sum_univ_two] at hsum
  omega

example :
    unitFlowShopTransportationDelaysReleaseTimesDec (bitEncode (twoZero 5)) = true ∧
      unitFlowShopTransportationDelaysReleaseTimesDec (bitEncode (twoZero 4)) = false ∧
      unitFlowShopTransportationDelaysReleaseTimesDec (bitEncode (twoZero 3)) = false := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · simp [unitFlowShopTransportationDelaysReleaseTimesDec, bitDecode_bitEncode, WellFormed,
      twoZero_five]
  · simp [unitFlowShopTransportationDelaysReleaseTimesDec, bitDecode_bitEncode,
      twoZero_le_four_infeasible (K := 4) (by decide)]
  · simp [unitFlowShopTransportationDelaysReleaseTimesDec, bitDecode_bitEncode,
      twoZero_le_four_infeasible (K := 3) (by decide)]

-- Empty job list with bound `0` is accepted.
example :
    unitFlowShopTransportationDelaysReleaseTimesDec
      (bitEncode (([], 0) : UnitFlowShopTransportationDelaysReleaseTimesInstance)) = true := by
  classical
  have hfeas : UnitFlowShopTransportationDelaysReleaseTimesFeasible ([], 0) :=
    ⟨fun _ j => Fin.elim0 j, ⟨fun _ => ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩,
      fun j => Fin.elim0 j⟩, fun j => Fin.elim0 j, by simp⟩
  simp [unitFlowShopTransportationDelaysReleaseTimesDec, bitDecode_bitEncode, WellFormed, hfeas]

end CSLibExtTest.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimesHardness
