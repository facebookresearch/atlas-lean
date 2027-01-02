/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletionSatDecPolyManyOneRedMultipurposeParallelPrecedenceTotalCompletion
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tests for the SAT reduction to `PMPM|prec; pᵢ = 1|∑Cᵢ`

Checks a feasible instance with a precedence arc and a restricted machine set, an instance whose
bound is below the forced total completion time, malformed instances, and undecodable input. A
corollary of the reduction distinguishes satisfiable and unsatisfiable CNF encodings and malformed
SAT input.

Source:
J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence constraints",
Operations Research 26 (1978), 22-35, doi:10.1287/opre.26.1.22.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletionSatDecPolyManyOneRedMultipurposeParallelPrecedenceTotalCompletion

open MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletion
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs
  (Operation opLength MPMWellFormed)
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed)
open MetaMathlibExt.BitstringEncoding
open Cslib.CookLevin

-- Every chain of arcs of `[(0, 1)]` runs from job `0` to job `1`.
private theorem transGen_arc {n : ℕ} {x y : Fin n} (h : Relation.TransGen (Prec [(0, 1)]) x y) :
    (x : ℕ) = 0 ∧ (y : ℕ) = 1 := by
  induction h with
  | single h =>
    simp only [Prec, List.mem_singleton, Prod.mk.injEq] at h
    exact h
  | tail _ h ih =>
    simp only [Prec, List.mem_singleton, Prod.mk.injEq] at h
    omega

private theorem arc_wellFormed (n : ℕ) (h : 2 ≤ n) : PrecWellFormed n [(0, 1)] := by
  refine ⟨by simp; omega, fun j hj => ?_⟩
  have := transGen_arc hj
  omega

/-- Two machines; job `2` may only use machine `1`, and job `0` precedes job `1`. -/
private def positive : MultipurposeParallelPrecedenceTotalCompletionInstance :=
  ((2, [[(1, [1, 2])], [(1, [1, 2])], [(1, [1])]], 4), [(0, 1)])

private theorem positive_wellFormed : WellFormed positive := by
  refine ⟨by decide, ?_, ?_, arc_wellFormed 3 (by omega)⟩
  · simp [MPMWellFormed, positive]
  · simp [positive]

private theorem positive_feasible :
    MultipurposeParallelPrecedenceTotalCompletionFeasible positive := by
  refine ⟨fun t => if (t.1 : ℕ) = 0 then 2 else 1, fun t => if (t.1 : ℕ) = 1 then 1 else 0,
    ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · decide
  · decide
  · decide
  · unfold Prec
    decide
  · decide

private theorem positive_accepted :
    multipurposeParallelPrecedenceTotalCompletionDec (bitEncode positive) = true := by
  classical
  simp [multipurposeParallelPrecedenceTotalCompletionDec, positive_wellFormed, positive_feasible]

/-- The arc forces job `1` to complete at time `2` or later, so `∑ Cᵢ ≥ 3 > 2`. -/
private def negative : MultipurposeParallelPrecedenceTotalCompletionInstance :=
  ((2, [[(1, [1, 2])], [(1, [1, 2])]], 2), [(0, 1)])

private theorem negative_infeasible :
    ¬ MultipurposeParallelPrecedenceTotalCompletionFeasible negative := by
  rintro ⟨a, σ, -, hprec, hsum⟩
  let t₀ : Operation negative.1 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let t₁ : Operation negative.1 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  have hne : t₀ ≠ t₁ := by decide
  have hp := hprec t₀ t₁ (by simp [Prec, negative, t₀, t₁])
  have hle := Finset.sum_le_sum_of_subset (f := fun t => σ t + opLength negative.1 t)
    (Finset.subset_univ {t₀, t₁})
  rw [Finset.sum_pair hne] at hle
  have h₀ : opLength negative.1 t₀ = 1 := rfl
  have h₁ : opLength negative.1 t₁ = 1 := rfl
  have hK : negative.1.2.2 = 2 := rfl
  omega

private theorem negative_rejected :
    multipurposeParallelPrecedenceTotalCompletionDec (bitEncode negative) = false := by
  classical
  simp [multipurposeParallelPrecedenceTotalCompletionDec, negative_infeasible]

private theorem cycle_rejected : multipurposeParallelPrecedenceTotalCompletionDec
    (bitEncode (((2, [[(1, [1])], [(1, [2])]], 5), [(0, 1), (1, 0)]) :
      MultipurposeParallelPrecedenceTotalCompletionInstance)) = false := by
  classical
  have hcyc : ¬ PrecWellFormed 2 [(0, 1), (1, 0)] := by
    rintro ⟨-, h⟩
    exact h ⟨0, by omega⟩ (Relation.TransGen.tail (Relation.TransGen.single (b := ⟨1, by omega⟩)
      (by simp [Prec])) (by simp [Prec]))
  simp [multipurposeParallelPrecedenceTotalCompletionDec, WellFormed, hcyc]

private theorem long_job_rejected : multipurposeParallelPrecedenceTotalCompletionDec
    (bitEncode (((1, [[(2, [1])]], 5), []) :
      MultipurposeParallelPrecedenceTotalCompletionInstance)) = false := by
  classical
  simp [multipurposeParallelPrecedenceTotalCompletionDec, WellFormed]

private theorem bad_machine_rejected : multipurposeParallelPrecedenceTotalCompletionDec
    (bitEncode (((1, [[(1, [2])]], 5), []) :
      MultipurposeParallelPrecedenceTotalCompletionInstance)) = false := by
  classical
  simp [multipurposeParallelPrecedenceTotalCompletionDec, WellFormed, MPMWellFormed]

private theorem undecodable_rejected :
    multipurposeParallelPrecedenceTotalCompletionDec [] = false :=
  rfl

private def satFormula : CNF := [[(3, true), (4, false)], [(3, false), (4, true)]]

private def unsatFormula : CNF := [[(3, true)], [(3, false)]]

private theorem satFormula_satisfiable : CNFSat satFormula := by
  refine ⟨fun _ => true, ?_⟩
  intro c hc
  simp only [satFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨3, true, by simp, rfl⟩
  · exact ⟨4, true, by simp, rfl⟩

private theorem unsatFormula_unsatisfiable : ¬ CNFSat unsatFormula := by
  rintro ⟨v, hv⟩
  have ht := hv [(3, true)] (by simp [unsatFormula])
  have hf := hv [(3, false)] (by simp [unsatFormula])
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

private theorem reduction_distinguishes_inputs :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      multipurposeParallelPrecedenceTotalCompletionDec (f (encodeCNF satFormula)) = true ∧
      multipurposeParallelPrecedenceTotalCompletionDec (f (encodeCNF unsatFormula)) = false ∧
      multipurposeParallelPrecedenceTotalCompletionDec (f []) = false := by
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_multipurposeParallelPrecedenceTotalCompletion
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hcorrect]
    exact sat_encoded_accepted
  · rw [← hcorrect]
    exact unsat_encoded_rejected
  · rw [← hcorrect]
    exact sat_undecodable_rejected

end CSLibExtTest.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletionSatDecPolyManyOneRedMultipurposeParallelPrecedenceTotalCompletion
