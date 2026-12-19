/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasksSatDecPolyManyOneRedTwoProcessorJobShopThreeTasks

/-!
# Tests for the two-processor three-task scheduling reduction

The separator and two item jobs exercise both processors, precedence, nonoverlap,
injectivity, and the deadline. Rejection cases distinguish infeasibility from malformed input.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorJobShopThreeTasks

open MetaMathlibExt.Complexity.NPComplete
open TwoProcessorJobShopThreeTasks JobShopScheduling MetaMathlibExt.BitstringEncoding

private abbrev balanced : JobShopSchedulingInstance :=
  (2, [[(2, 2), (2, 1), (2, 2)], [(2, 1)], [(2, 1)]], 6)

private def balancedStart (t : Task balanced) : ℕ :=
  if t.1.val = 0 then 2 * t.2.val else if t.1.val = 1 then 0 else 4

private theorem balanced_feasible : JobShopSchedulingFeasible balanced :=
  ⟨balancedStart, by decide, by decide, by decide,
    by decide⟩

example : twoProcessorJobShopThreeTasksDec (bitEncode balanced) = true := by
  have hw : TwoProcessorJobShopThreeTasks.WellFormed balanced := by
    unfold TwoProcessorJobShopThreeTasks.WellFormed JobShopScheduling.WellFormed
    decide
  simp [twoProcessorJobShopThreeTasksDec, hw, balanced_feasible]

private abbrev tooShort : JobShopSchedulingInstance :=
  (2, [[(2, 2), (2, 1), (2, 2)]], 5)

private theorem tooShort_infeasible : ¬ JobShopSchedulingFeasible tooShort := by
  rintro ⟨σ, _, _, hchain, hdeadline⟩
  have h01 := hchain ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
  have h12 := hchain ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ rfl
  have h2 := hdeadline ⟨0, by decide⟩ ⟨2, by decide⟩ rfl
  change σ _ + 2 ≤ σ _ at h01 h12
  change σ _ + 2 ≤ 5 at h2
  omega

example : TwoProcessorJobShopThreeTasks.WellFormed tooShort ∧
    twoProcessorJobShopThreeTasksDec (bitEncode tooShort) = false := by
  refine ⟨by unfold TwoProcessorJobShopThreeTasks.WellFormed JobShopScheduling.WellFormed
             decide, ?_⟩
  simp [twoProcessorJobShopThreeTasksDec, tooShort_infeasible]

example : twoProcessorJobShopThreeTasksDec
    (bitEncode ((2, [[(1, 1), (1, 2), (1, 1), (1, 2)]], 4) :
      JobShopSchedulingInstance)) = false := by
  have hw : ¬ TwoProcessorJobShopThreeTasks.WellFormed
      (2, [[(1, 1), (1, 2), (1, 1), (1, 2)]], 4) := by
    unfold TwoProcessorJobShopThreeTasks.WellFormed JobShopScheduling.WellFormed
    decide
  simp [twoProcessorJobShopThreeTasksDec, hw]

example : twoProcessorJobShopThreeTasksDec
    (bitEncode ((2, [[(1, 1), (1, 1)]], 5) : JobShopSchedulingInstance)) = false := by
  have hw : ¬ TwoProcessorJobShopThreeTasks.WellFormed (2, [[(1, 1), (1, 1)]], 5) := by
    unfold TwoProcessorJobShopThreeTasks.WellFormed JobShopScheduling.WellFormed
    decide
  simp [twoProcessorJobShopThreeTasksDec, hw]

example : twoProcessorJobShopThreeTasksDec [true] = false := rfl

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
  simp [satDec, hx]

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

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    twoProcessorJobShopThreeTasksDec (f (encodeCNF satFormula)) = true ∧
    twoProcessorJobShopThreeTasksDec (f (encodeCNF unsatFormula)) = false ∧
    twoProcessorJobShopThreeTasksDec (f []) = false := by
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_twoProcessorJobShopThreeTasks
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hcorrect]
    exact sat_encoded_accepted
  · rw [← hcorrect]
    exact unsat_encoded_rejected
  · rw [← hcorrect]
    exact sat_undecodable_rejected

end CSLibExtTest.Complexity.NPComplete.TwoProcessorJobShopThreeTasks
