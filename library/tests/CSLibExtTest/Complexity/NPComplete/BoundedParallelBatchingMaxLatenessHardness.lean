/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BoundedParallelBatchingMaxLatenessHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the SAT reduction to BOUNDED PARALLEL-BATCHING MAXIMUM LATENESS

Tests in this file:
* `npHard_from_reduction`: NP-hardness transfer from SAT via
  `satDec_polyManyOneRed_boundedParallelBatchingMaxLateness`.
* `reduction_distinguishes_inputs`: the reduction map sends an encoded satisfiable CNF to an
  accepted bit string, and sends both an encoded unsatisfiable CNF and the empty undecodable bit
  string to rejected bit strings.
* `zeroGadget_accepted`: the `b = 2` gadget instance for the zero PARTITION list `[0]` is well
  formed and accepted.
* `oddGadget_rejected`: the `b = 2` gadget instance for the odd-sum PARTITION list `[1]` is well
  formed and rejected.
* `pairGadget_accepted`: the `b = 2` two-due-date gadget instance for the balanced PARTITION list
  `[1, 1]` is well formed and accepted.
-/

namespace CSLibExtTest.Complexity.NPComplete.BoundedParallelBatchingMaxLatenessHardness

open MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingMaxLateness
open MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletion
  (BoundedParallelBatchingReleaseCompletionInstance numJobs proc batchLength IsBatchSequence
    completion)
open MetaMathlibExt.BitstringEncoding
open Cslib.CookLevin

private theorem npHard_from_reduction :
    Cslib.Complexity.NPHard boundedParallelBatchingMaxLatenessDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_boundedParallelBatchingMaxLateness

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

private theorem reduction_distinguishes_inputs :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      boundedParallelBatchingMaxLatenessDec (f (encodeCNF satFormula)) = true ∧
      boundedParallelBatchingMaxLatenessDec (f (encodeCNF unsatFormula)) = false ∧
      boundedParallelBatchingMaxLatenessDec (f []) = false := by
  classical
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_boundedParallelBatchingMaxLateness
  have hsat : satDec (encodeCNF satFormula) = true := by
    have hx : encodeCNF satFormula ∈ SATLang := ⟨satFormula, rfl, satFormula_satisfiable⟩
    simp only [satDec, ite_eq_left hx]
  have hunsat : satDec (encodeCNF unsatFormula) = false := by
    have hnot : ¬ IsSATEncoded (encodeCNF unsatFormula) := by
      rintro ⟨φ, he, hφ⟩
      exact unsatFormula_unsatisfiable (encodeCNF_injective he ▸ hφ)
    simp [satDec, SATLang, hnot]
  have hnil : satDec [] = false := by
    have hnot : ¬ IsSATEncoded [] := by
      rintro ⟨φ, he, _⟩
      have hd : decodeCNF [] = none := rfl
      rw [← he, decodeCNF_encodeCNF] at hd
      cases hd
    simp [satDec, SATLang, hnot]
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hcorrect]; exact hsat
  · rw [← hcorrect]; exact hunsat
  · rw [← hcorrect]; exact hnil

private abbrev zeroGadget : BoundedParallelBatchingReleaseCompletionInstance :=
  (2, [(1, 1), (1, 2), (1, 2), (1, 2)], 0)

private theorem zeroGadget_accepted :
    WellFormed zeroGadget ∧
      boundedParallelBatchingMaxLatenessDec (bitEncode zeroGadget) = true := by
  have hw : WellFormed zeroGadget := by unfold WellFormed; decide
  have hf : BoundedParallelBatchingMaxLatenessFeasible zeroGadget := by
    refine ⟨fun j => if j.1 < 2 then 0 else 1, fun k => k,
      by unfold IsBatchSequence; decide, fun k => ?_, by decide⟩
    by_cases hk : k < 2
    · interval_cases k <;> decide
    · rw [Finset.filter_false_of_mem fun j _ => by dsimp only; split_ifs <;> omega]
      simp
  refine ⟨hw, ?_⟩
  simp [boundedParallelBatchingMaxLatenessDec, bitDecode_bitEncode, hw, hf]

private abbrev oddGadget : BoundedParallelBatchingReleaseCompletionInstance :=
  (2, [(10, 11), (12, 21), (8, 21), (8, 21)], 0)

private theorem oddGadget_rejected :
    WellFormed oddGadget ∧
      boundedParallelBatchingMaxLatenessDec (bitEncode oddGadget) = false := by
  have hw : WellFormed oddGadget := by unfold WellFormed; decide
  have hnf : ¬ BoundedParallelBatchingMaxLatenessFeasible oddGadget := by
    rintro ⟨B, S, hseq, _, hdue⟩
    have hge (j : Fin 4) : proc oddGadget j ≤ batchLength (proc oddGadget) B (B j) :=
      Finset.le_sup (f := proc oddGadget) (by simp)
    have h0 : 10 ≤ batchLength (proc oddGadget) B (B 0) := hge 0
    have h1 : 12 ≤ batchLength (proc oddGadget) B (B 1) := hge 1
    have hd0 : S (B 0) + batchLength (proc oddGadget) B (B 0) ≤ 11 := hdue 0
    have hd1 : S (B 1) + batchLength (proc oddGadget) B (B 1) ≤ 21 := hdue 1
    have h01 : B 0 ≠ B 1 := by
      intro heq
      rw [heq] at hd0
      omega
    rcases lt_or_gt_of_ne h01 with hlt | hgt
    · have := hseq 0 1 hlt
      omega
    · have := hseq 1 0 hgt
      omega
  refine ⟨hw, ?_⟩
  simp [boundedParallelBatchingMaxLatenessDec, bitDecode_bitEncode, hnf]

private abbrev pairGadget : BoundedParallelBatchingReleaseCompletionInstance :=
  (2, [(18, 86), (66, 86), (20, 170), (68, 170), (16, 170), (64, 170), (16, 170), (64, 170)], 0)

private theorem pairGadget_accepted :
    WellFormed pairGadget ∧
      boundedParallelBatchingMaxLatenessDec (bitEncode pairGadget) = true := by
  have hw : WellFormed pairGadget := by unfold WellFormed; decide
  have hf : BoundedParallelBatchingMaxLatenessFeasible pairGadget := by
    let B : Fin 8 → ℕ := fun j => [0, 1, 0, 3, 2, 1, 2, 3].getD j.1 0
    let S : ℕ → ℕ := fun k => [0, 20, 86, 102].getD k 170
    refine ⟨B, S, by unfold IsBatchSequence; decide, fun k => ?_, by decide⟩
    by_cases hk : k < 4
    · interval_cases k <;> decide
    · rw [Finset.filter_false_of_mem fun j _ => by
        have hj : j.1 < 8 := j.2
        dsimp only [B]
        interval_cases j.1 <;> simp <;> omega]
      simp
  refine ⟨hw, ?_⟩
  simp [boundedParallelBatchingMaxLatenessDec, bitDecode_bitEncode, hw, hf]

end CSLibExtTest.Complexity.NPComplete.BoundedParallelBatchingMaxLatenessHardness
