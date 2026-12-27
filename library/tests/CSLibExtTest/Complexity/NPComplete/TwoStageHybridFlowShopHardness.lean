/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoStageHybridFlowShopHardness

/-!
# Tests for the SAT reduction to TWO-STAGE HYBRID FLOW SHOP

Covers the exact statement type of `satDec_polyManyOneRed_twoStageHybridFlowShop`, feasible and
infeasible schedules (a two-machine balanced schedule, an empty job list, an odd-sum partition
image, a stage-2 bottleneck, and a bound below a job's total time), malformed and undecodable
inputs, and the reduction on satisfiable, unsatisfiable and malformed SAT encodings.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoStageHybridFlowShopHardness

open MetaMathlibExt.Complexity.NPComplete.TwoStageHybridFlowShop
open MetaMathlibExt.BitstringEncoding
open Cslib.CookLevin

example :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoStageHybridFlowShopDec :=
  satDec_polyManyOneRed_twoStageHybridFlowShop

/-- Partition `[1, 2, 3]` gives jobs `(8, 1), (16, 1), (24, 1)` and bound `26`: jobs 0 and 1 run
on stage-1 machine 0 (`[0, 8)` and `[8, 24)`), job 2 on machine 1 (`[0, 24)`), and stage 2 runs
them on `[8, 9)`, `[24, 25)` and `[25, 26)`. -/
private def balancedInst : TwoStageHybridFlowShopInstance :=
  ([(8, 1), (16, 1), (24, 1)], 26)

private theorem balancedInst_accepted :
    twoStageHybridFlowShopDec (bitEncode balancedInst) = true := by
  classical
  have hwf : WellFormed balancedInst := by unfold WellFormed balancedInst; decide
  have hfeas : TwoStageHybridFlowShopFeasible balancedInst := by
    refine ⟨fun j => match j.1 with | 0 => 0 | 1 => 0 | _ => 1,
      fun j => match j.1 with | 0 => 0 | 1 => 8 | _ => 0,
      fun j => match j.1 with | 0 => 8 | 1 => 24 | _ => 25, ?_, ?_, ?_, ?_⟩ <;> decide
  simp [twoStageHybridFlowShopDec, bitDecode_bitEncode, hwf, hfeas]

/-- Degenerate empty job list with bound `0` is well-formed and feasible. -/
private theorem empty_accepted :
    twoStageHybridFlowShopDec (bitEncode (([] : List (ℕ × ℕ)), 0)) = true := by
  classical
  have hwf : WellFormed (([] : List (ℕ × ℕ)), 0) := by intro job h; cases h
  have hfeas : TwoStageHybridFlowShopFeasible (([] : List (ℕ × ℕ)), 0) :=
    ⟨Fin.elim0, Fin.elim0, Fin.elim0,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  simp [twoStageHybridFlowShopDec, bitDecode_bitEncode, hwf, hfeas]

/-- Three jobs of length `(8, 1)` cannot finish by bound `14`: two share a stage-1 machine and
require at least `16` at stage 1, exceeding `14 - 1 = 13`. -/
private theorem oddPartition_rejected :
    twoStageHybridFlowShopDec (bitEncode (([(8, 1), (8, 1), (8, 1)], 14) :
      TwoStageHybridFlowShopInstance)) = false := by
  classical
  have hinfeas : ¬ TwoStageHybridFlowShopFeasible ([(8, 1), (8, 1), (8, 1)], 14) := by
    rintro ⟨μ, s₁, s₂, h₁, -, hflow, hK⟩
    have hf0 := hflow ⟨0, by decide⟩
    have hf1 := hflow ⟨1, by decide⟩
    have hf2 := hflow ⟨2, by decide⟩
    have hk0 := hK ⟨0, by decide⟩
    have hk1 := hK ⟨1, by decide⟩
    have hk2 := hK ⟨2, by decide⟩
    have hm0 : (μ ⟨0, by decide⟩).val < 2 := (μ ⟨0, by decide⟩).isLt
    have hm1 : (μ ⟨1, by decide⟩).val < 2 := (μ ⟨1, by decide⟩).isLt
    have hm2 : (μ ⟨2, by decide⟩).val < 2 := (μ ⟨2, by decide⟩).isLt
    have h01 : μ ⟨0, by decide⟩ = μ ⟨1, by decide⟩ →
        s₁ ⟨0, by decide⟩ + 8 ≤ s₁ ⟨1, by decide⟩ ∨
          s₁ ⟨1, by decide⟩ + 8 ≤ s₁ ⟨0, by decide⟩ :=
      h₁ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    have h02 : μ ⟨0, by decide⟩ = μ ⟨2, by decide⟩ →
        s₁ ⟨0, by decide⟩ + 8 ≤ s₁ ⟨2, by decide⟩ ∨
          s₁ ⟨2, by decide⟩ + 8 ≤ s₁ ⟨0, by decide⟩ :=
      h₁ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
    have h12 : μ ⟨1, by decide⟩ = μ ⟨2, by decide⟩ →
        s₁ ⟨1, by decide⟩ + 8 ≤ s₁ ⟨2, by decide⟩ ∨
          s₁ ⟨2, by decide⟩ + 8 ≤ s₁ ⟨1, by decide⟩ :=
      h₁ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
    change s₁ _ + 8 ≤ s₂ _ at hf0 hf1 hf2
    change s₂ _ + 1 ≤ 14 at hk0 hk1 hk2
    by_cases e01 : μ ⟨0, by decide⟩ = μ ⟨1, by decide⟩
    · rcases h01 e01 with h | h <;> omega
    · by_cases e02 : μ ⟨0, by decide⟩ = μ ⟨2, by decide⟩
      · rcases h02 e02 with h | h <;> omega
      · have e12 : μ ⟨1, by decide⟩ = μ ⟨2, by decide⟩ := by
          apply Fin.ext
          have n01 : (μ ⟨0, by decide⟩).val ≠ (μ ⟨1, by decide⟩).val := fun h => e01 (Fin.ext h)
          have n02 : (μ ⟨0, by decide⟩).val ≠ (μ ⟨2, by decide⟩).val := fun h => e02 (Fin.ext h)
          omega
        rcases h12 e12 with h | h <;> omega
  simp [twoStageHybridFlowShopDec, bitDecode_bitEncode, hinfeas]

/-- Stage-2 bottleneck: two jobs `(1, 2)` finish stage 1 at time at least `1` and need `4` units
on the single stage-2 machine, so bound `4` is infeasible. -/
private theorem stage2_bottleneck_rejected :
    twoStageHybridFlowShopDec (bitEncode (([(1, 2), (1, 2)], 4) :
      TwoStageHybridFlowShopInstance)) = false := by
  classical
  have hinfeas : ¬ TwoStageHybridFlowShopFeasible ([(1, 2), (1, 2)], 4) := by
    rintro ⟨-, s₁, s₂, -, h₂, hflow, hK⟩
    have h := h₂ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    have f0 := hflow ⟨0, by decide⟩
    have f1 := hflow ⟨1, by decide⟩
    have k0 := hK ⟨0, by decide⟩
    have k1 := hK ⟨1, by decide⟩
    change s₂ _ + 2 ≤ s₂ _ ∨ s₂ _ + 2 ≤ s₂ _ at h
    change s₁ _ + 1 ≤ s₂ _ at f0 f1
    change s₂ _ + 2 ≤ 4 at k0 k1
    omega
  simp [twoStageHybridFlowShopDec, bitDecode_bitEncode, hinfeas]

/-- Bound below a single job's combined processing time is infeasible. -/
private theorem bound_below_job_rejected :
    twoStageHybridFlowShopDec (bitEncode (([(3, 2)], 4) :
      TwoStageHybridFlowShopInstance)) = false := by
  classical
  have hinfeas : ¬ TwoStageHybridFlowShopFeasible ([(3, 2)], 4) := by
    rintro ⟨-, s₁, s₂, -, -, hflow, hK⟩
    have f0 := hflow ⟨0, by decide⟩
    have k0 := hK ⟨0, by decide⟩
    change s₁ _ + 3 ≤ s₂ _ at f0
    change s₂ _ + 2 ≤ 4 at k0
    omega
  simp [twoStageHybridFlowShopDec, bitDecode_bitEncode, hinfeas]

/-- Malformed instances with a zero stage-1 or stage-2 processing time are rejected. -/
private theorem malformed_stage1_rejected :
    twoStageHybridFlowShopDec (bitEncode (([(0, 1)], 5) :
      TwoStageHybridFlowShopInstance)) = false := by
  classical
  have hwf : ¬ WellFormed ([(0, 1)], 5) := by unfold WellFormed; decide
  simp [twoStageHybridFlowShopDec, bitDecode_bitEncode, hwf]

private theorem malformed_stage2_rejected :
    twoStageHybridFlowShopDec (bitEncode (([(1, 0)], 5) :
      TwoStageHybridFlowShopInstance)) = false := by
  classical
  have hwf : ¬ WellFormed ([(1, 0)], 5) := by unfold WellFormed; decide
  simp [twoStageHybridFlowShopDec, bitDecode_bitEncode, hwf]

/-- Undecodable bit strings are rejected. -/
private theorem undecodable_nil_rejected : twoStageHybridFlowShopDec [] = false := rfl

private theorem undecodable_true_rejected : twoStageHybridFlowShopDec [true] = false := rfl

/-! ### Reduction on satisfiable, unsatisfiable and malformed SAT encodings -/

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
      twoStageHybridFlowShopDec (f (encodeCNF satFormula)) = true ∧
      twoStageHybridFlowShopDec (f (encodeCNF unsatFormula)) = false ∧
      twoStageHybridFlowShopDec (f []) = false := by
  classical
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_twoStageHybridFlowShop
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hcorrect]
    have hx : encodeCNF satFormula ∈ SATLang := ⟨satFormula, rfl, satFormula_satisfiable⟩
    simp only [satDec, ite_eq_left hx]
  · rw [← hcorrect]
    have hnot : ¬ IsSATEncoded (encodeCNF unsatFormula) := by
      rintro ⟨φ, he, hφ⟩
      exact unsatFormula_unsatisfiable (encodeCNF_injective he ▸ hφ)
    simp [satDec, SATLang, hnot]
  · rw [← hcorrect]
    have hnot : ¬ IsSATEncoded [] := by
      rintro ⟨φ, he, _⟩
      have hd := decodeCNF_encodeCNF φ
      rw [he] at hd
      simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
    simp [satDec, SATLang, hnot]

end CSLibExtTest.Complexity.NPComplete.TwoStageHybridFlowShopHardness
