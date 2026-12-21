/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletionHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the SAT reduction to `1|prec;p_i=1;p-batch;b<n|ΣC_i`

Checks that the proved reduction
`satDec_polyManyOneRed_unitPrecedenceParallelBatchingTotalCompletion` distinguishes a satisfiable
CNF formula, an unsatisfiable CNF formula, and an undecodable SAT bitstring, transfers NP-hardness
from `satDec` to `unitPrecedenceParallelBatchingTotalCompletionDec`, and witnesses the three-slot
total-completion threshold `12` versus `11` on six unit jobs with batch capacity `2` and three
disjoint chains of length `2`.

The SAT/UNSAT/undecodable input-distinguishing test pattern is adapted from the module
`ConjunctiveQueryContainmentSatDecPolyManyOneRedConjunctiveQueryContainment` of
`CSLibExtTest.Complexity.NPComplete`, and the small-instance scheduling test helpers follow
`CSLibExtTest.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletionDefs`.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletionHardness

open MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletion
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingInstance Prec running taskLength)
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletion
  (PrecedenceConstrainedSchedulingTotalCompletionFeasible)
open MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespan (WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open Cslib.CookLevin

private def satFormula : CNF := [[(0, true), (1, false)], [(0, false), (1, true)]]

private def unsatFormula : CNF := [[(0, true)], [(0, false)]]

private theorem satFormula_satisfiable : CNFSat satFormula := by
  refine ⟨fun _ => true, ?_⟩
  intro c hc
  simp only [satFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨0, true, by simp, rfl⟩
  · exact ⟨1, true, by simp, rfl⟩

private theorem unsatFormula_unsatisfiable : ¬ CNFSat unsatFormula := by
  rintro ⟨v, hv⟩
  have ht := hv [(0, true)] (by simp [unsatFormula])
  have hf := hv [(0, false)] (by simp [unsatFormula])
  simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, ht⟩ := ht
  obtain ⟨_, _, ⟨rfl, rfl⟩, hf⟩ := hf
  simp_all

private theorem sat_encoded_accepted : satDec (encodeCNF satFormula) = true := by
  classical
  have hx : encodeCNF satFormula ∈ SATLang := ⟨satFormula, rfl, satFormula_satisfiable⟩
  simp only [satDec, ite_eq_left hx]

private theorem unsat_encoded_rejected : satDec (encodeCNF unsatFormula) = false := by
  classical
  have hnot : ¬ IsSATEncoded (encodeCNF unsatFormula) := by
    rintro ⟨φ, he, hφ⟩
    exact unsatFormula_unsatisfiable (encodeCNF_injective he ▸ hφ)
  simp [satDec, SATLang, hnot]

private theorem sat_undecodable_rejected : satDec [] = false := by
  classical
  have hnot : ¬ IsSATEncoded [] := by
    rintro ⟨φ, he, _⟩
    have hd := decodeCNF_encodeCNF φ
    rw [he] at hd
    simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
  simp [satDec, SATLang, hnot]

/-- The proved polynomial-time reduction maps a satisfiable CNF formula to a yes-instance and both
an unsatisfiable CNF formula and an undecodable bitstring to no-instances. -/
private theorem reduction_distinguishes_inputs :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      unitPrecedenceParallelBatchingTotalCompletionDec (f (encodeCNF satFormula)) = true ∧
      unitPrecedenceParallelBatchingTotalCompletionDec (f (encodeCNF unsatFormula)) = false ∧
      unitPrecedenceParallelBatchingTotalCompletionDec (f []) = false := by
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_unitPrecedenceParallelBatchingTotalCompletion
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hcorrect]; exact sat_encoded_accepted
  · rw [← hcorrect]; exact unsat_encoded_rejected
  · rw [← hcorrect]; exact sat_undecodable_rejected

/-- NP-hardness follows by composing `satDec_npHard` with the proved reduction. -/
private theorem npHard_from_reduction :
    Cslib.Complexity.NPHard unitPrecedenceParallelBatchingTotalCompletionDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_unitPrecedenceParallelBatchingTotalCompletion

/-- Six unit jobs with batch capacity `2`, three anchor pairs `(0, 1)`, `(2, 3)`, `(4, 5)`, and
bound `K`: three disjoint two-job chains (the reduction's anchor pairs without their dummy jobs)
have optimal total completion `12`. -/
private abbrev sixJobs (K : ℕ) : PrecedenceConstrainedSchedulingInstance :=
  ([1, 1, 1, 1, 1, 1], 2, [(0, 1), (2, 3), (4, 5)], K)

private theorem sixJobs_wellFormed (K : ℕ) (hK : K = 12 ∨ K = 11) : WellFormed (sixJobs K) := by
  rcases hK with rfl | rfl <;>
  · refine ⟨⟨by decide, by decide, by decide, { irrefl := ?_, trans := ?_ }, by decide⟩,
      by decide⟩
    · unfold Prec; decide
    · unfold Prec; decide

private theorem sixJobs_twelve_accepted :
    unitPrecedenceParallelBatchingTotalCompletionDec (bitEncode (sixJobs 12)) = true := by
  have hfeas : PrecedenceConstrainedSchedulingTotalCompletionFeasible (sixJobs 12) := by
    let σ : Fin 6 → ℕ := fun t =>
      match t.1 with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 2 | 4 => 0 | _ => 1
    refine ⟨σ, fun u => ?_, by unfold Prec; decide, by decide⟩
    by_cases hu : u < 3
    · interval_cases u <;> decide
    · unfold running
      rw [Finset.filter_false_of_mem fun t _ => by
        have hl : taskLength (sixJobs 12) t = 1 := by fin_cases t <;> rfl
        rw [hl]; fin_cases t <;> simp only [σ] <;> omega]
      simp
  simp [unitPrecedenceParallelBatchingTotalCompletionDec, bitDecode_bitEncode,
    sixJobs_wellFormed 12 (.inl rfl), hfeas]

private theorem sixJobs_eleven_rejected :
    unitPrecedenceParallelBatchingTotalCompletionDec (bitEncode (sixJobs 11)) = false := by
  have hinfeas : ¬ PrecedenceConstrainedSchedulingTotalCompletionFeasible (sixJobs 11) := by
    rintro ⟨σ, hcap, -, hsum⟩
    have htl : ∀ t : Fin 6, taskLength (sixJobs 11) t = 1 := fun t => by fin_cases t <;> rfl
    have hcap' (u : ℕ) : (Finset.univ.filter fun t : Fin 6 => σ t = u).card ≤ 2 := by
      have heq : running (sixJobs 11) σ u = Finset.univ.filter fun t : Fin 6 => σ t = u := by
        ext t; simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, htl]; omega
      rw [← heq]; exact hcap u
    let g : Fin 6 → ℕ := fun t =>
      if σ t = 0 then 3 else if σ t = 1 then 2 else if σ t = 2 then 1 else 0
    have hge : 24 ≤ (∑ t : Fin 6, (σ t + 1)) + ∑ t : Fin 6, g t := by
      rw [← Finset.sum_add_distrib]
      calc 24 = ∑ _t : Fin 6, 4 := by decide
        _ ≤ ∑ t : Fin 6, ((σ t + 1) + g t) := Finset.sum_le_sum fun t _ => by
          dsimp only [g]; split_ifs <;> omega
    have hg : (∑ t : Fin 6, g t) ≤ 12 := by
      have hsplit : ∀ t : Fin 6,
          g t = (if σ t = 0 then 3 else 0) + (if σ t = 1 then 2 else 0) +
            (if σ t = 2 then 1 else 0) := fun t => by dsimp only [g]; split_ifs <;> omega
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul]
      have h0 := hcap' 0
      have h1 := hcap' 1
      have h2 := hcap' 2
      omega
    have hsum' : (∑ t : Fin 6, (σ t + 1)) ≤ 11 := by
      change ∑ t : Fin 6, (σ t + taskLength (sixJobs 11) t) ≤ 11 at hsum
      simpa only [htl] using hsum
    omega
  simp [unitPrecedenceParallelBatchingTotalCompletionDec, bitDecode_bitEncode, hinfeas]

end CSLibExtTest.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletionHardness
