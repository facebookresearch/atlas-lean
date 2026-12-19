/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeMachinesSatDecPolyManyOneRedMultiprocessorTaskOpenShopThreeMachines
import Mathlib.Tactic.FinCases

/-!
# Three-processor open-shop decision examples

A three-job cyclic schedule exercises both kinds of resource exclusion. Separate examples
check the deadline, malformed stages, the processor count, and undecodable bit strings.
-/

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MultiprocessorTaskOpenShopThreeMachines
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance processingTime)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)

private def cyclicInstance : MultipurposeFlowShopThreeJobsInstance :=
  (3, [[0], [1], [2]], [[1, 1, 1], [1, 1, 1], [1, 1, 1]], 3)

private theorem cyclic_wellFormed : WellFormed cyclicInstance := by
  simp [WellFormed, StagesWellFormed, cyclicInstance]

private theorem cyclic_feasible :
    MultiprocessorTaskOpenShopThreeMachinesFeasible cyclicInstance := by
  refine ⟨fun j s => (j.val + s.val) % 3, ?_, ?_⟩
  · constructor
    · intro j s s' hne
      fin_cases j <;> fin_cases s <;> fin_cases s' <;>
        simp_all [cyclicInstance, processingTime]
    · intro j s j' s' hne hshare
      fin_cases j <;> fin_cases s <;> fin_cases j' <;> fin_cases s' <;>
        simp_all [cyclicInstance, processingTime]
  · intro j
    rw [completionTime, Finset.sup_le_iff]
    intro s _
    fin_cases j <;> fin_cases s <;> decide

example : multiprocessorTaskOpenShopThreeMachinesDec (bitEncode cyclicInstance) = true := by
  simp [multiprocessorTaskOpenShopThreeMachinesDec, cyclic_wellFormed, cyclic_feasible]

private def oversizedInstance : MultipurposeFlowShopThreeJobsInstance :=
  (3, [[0], [1], [2]], [[4, 1, 1]], 3)

private theorem oversized_infeasible :
    ¬MultiprocessorTaskOpenShopThreeMachinesFeasible oversizedInstance := by
  rintro ⟨σ, _, hbound⟩
  have h := hbound (0 : Fin 1)
  have htask := (Finset.le_sup (f := fun s =>
    σ (0 : Fin 1) s + processingTime oversizedInstance (0 : Fin 1) s)
    (Finset.mem_univ (0 : Fin 3))).trans h
  change σ (0 : Fin 1) (0 : Fin 3) + 4 ≤ 3 at htask
  omega

example : multiprocessorTaskOpenShopThreeMachinesDec (bitEncode oversizedInstance) = false := by
  simp [multiprocessorTaskOpenShopThreeMachinesDec, oversized_infeasible]

example : multiprocessorTaskOpenShopThreeMachinesDec
    (bitEncode ((3, [[0], [0]], [[1, 1]], 2) :
      MultipurposeFlowShopThreeJobsInstance)) = false := by
  simp [multiprocessorTaskOpenShopThreeMachinesDec, WellFormed, StagesWellFormed]

example : multiprocessorTaskOpenShopThreeMachinesDec
    (bitEncode ((2, [[0], [1]], [[1, 1]], 2) :
      MultipurposeFlowShopThreeJobsInstance)) = false := by
  simp [multiprocessorTaskOpenShopThreeMachinesDec, WellFormed]

example : multiprocessorTaskOpenShopThreeMachinesDec [] = false := by
  rfl

private def satisfiableFormula : Cslib.CookLevin.CNF := [[(0, true)], [(1, false)]]

private def contradictoryFormula : Cslib.CookLevin.CNF := [[(0, true)], [(0, false)]]

private theorem satisfiable_formula_sat : Cslib.CookLevin.CNFSat satisfiableFormula := by
  refine ⟨fun n => decide (n = 0), ?_⟩
  intro C hC
  simp only [satisfiableFormula, List.mem_cons] at hC
  rcases hC with rfl | rfl | h
  · exact ⟨0, true, by simp, rfl⟩
  · exact ⟨1, false, by simp, rfl⟩
  · cases h

private theorem contradictory_formula_not_sat : ¬Cslib.CookLevin.CNFSat contradictoryFormula := by
  rintro ⟨v, hv⟩
  have hp := hv [(0, true)] (by simp [contradictoryFormula])
  have hn := hv [(0, false)] (by simp [contradictoryFormula])
  simp only [List.mem_singleton, Prod.mk.injEq] at hp hn
  obtain ⟨x, b, ⟨rfl, rfl⟩, hp⟩ := hp
  obtain ⟨y, c, ⟨rfl, rfl⟩, hn⟩ := hn
  rw [hp] at hn
  contradiction

private theorem sat_encoded_iff (φ : Cslib.CookLevin.CNF) :
    Cslib.CookLevin.satDec (Cslib.CookLevin.encodeCNF φ) = true ↔ Cslib.CookLevin.CNFSat φ := by
  have key : Cslib.CookLevin.IsSATEncoded (Cslib.CookLevin.encodeCNF φ) ↔
      Cslib.CookLevin.CNFSat φ :=
    ⟨fun ⟨_, hψ, hs⟩ => Cslib.CookLevin.encodeCNF_injective hψ ▸ hs, fun hs => ⟨φ, rfl, hs⟩⟩
  rw [← key]
  unfold Cslib.CookLevin.satDec
  by_cases h : Cslib.CookLevin.encodeCNF φ ∈ Cslib.CookLevin.SATLang
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    exact ⟨fun hf => absurd hf Bool.false_ne_true, fun hs => absurd hs h⟩

private theorem sat_empty_rejected : Cslib.CookLevin.satDec [] = false := by
  classical
  have hbad : ¬Cslib.CookLevin.IsSATEncoded [] := by
    rintro ⟨φ, he, _⟩
    have hl := Cslib.CookLevin.encodeCNF_length φ
    rw [he] at hl
    simp only [List.length_nil] at hl
    omega
  simp [Cslib.CookLevin.satDec, Cslib.CookLevin.SATLang, hbad]

example : ∃ reduce : List Bool → List Bool, Cslib.Complexity.IsPolyTime reduce ∧
    multiprocessorTaskOpenShopThreeMachinesDec
      (reduce (Cslib.CookLevin.encodeCNF satisfiableFormula)) = true ∧
    multiprocessorTaskOpenShopThreeMachinesDec
      (reduce (Cslib.CookLevin.encodeCNF contradictoryFormula)) = false ∧
    multiprocessorTaskOpenShopThreeMachinesDec (reduce []) = false := by
  obtain ⟨reduce, hpoly, hcorrect⟩ :=
    satDec_polyManyOneRed_multiprocessorTaskOpenShopThreeMachines
  refine ⟨reduce, hpoly, ?_, ?_, ?_⟩
  · rw [← hcorrect]
    exact (sat_encoded_iff _).mpr satisfiable_formula_sat
  · rw [← hcorrect, Bool.eq_false_iff]
    exact fun h => contradictory_formula_not_sat ((sat_encoded_iff _).mp h)
  · rw [← hcorrect]
    exact sat_empty_rejected
