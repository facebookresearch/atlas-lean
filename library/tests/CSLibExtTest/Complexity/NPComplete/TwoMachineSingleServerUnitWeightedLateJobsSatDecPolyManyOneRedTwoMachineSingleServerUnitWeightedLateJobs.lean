/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedLateJobsSatDecPolyManyOneRedTwoMachineSingleServerUnitWeightedLateJobs
import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedLateJobs

private def satisfiable : CNF := [[(0, true), (1, false)], [(0, false)], [(1, false)]]

private def contradictory : CNF := [[(0, true)], [(0, false)]]

example : ∃ reduce : List Bool → List Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime reduce ∧
      twoMachineSingleServerUnitWeightedLateJobsDec (reduce (encodeCNF satisfiable)) = true ∧
      twoMachineSingleServerUnitWeightedLateJobsDec (reduce (encodeCNF contradictory)) = false ∧
      twoMachineSingleServerUnitWeightedLateJobsDec (reduce []) = false := by
  obtain ⟨reduce, htime, hcorrect⟩ :=
    satDec_polyManyOneRed_twoMachineSingleServerUnitWeightedLateJobs
  refine ⟨reduce, htime, ?_, ?_, ?_⟩
  · rw [← hcorrect, satDec_encodeCNF]
    refine ⟨fun _ => false, ?_⟩
    intro C hC
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl
    · exact ⟨1, false, by simp, rfl⟩
    · exact ⟨0, false, by simp, rfl⟩
    · exact ⟨1, false, by simp, rfl⟩
  · rw [← hcorrect, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hb, he⟩ := hv [(0, true)] (by simp [contradictory])
    obtain ⟨y, c, hc, he'⟩ := hv [(0, false)] (by simp [contradictory])
    simp only [List.mem_singleton, Prod.mk.injEq] at hb hc
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨rfl, rfl⟩ := hc
    rw [he] at he'
    contradiction
  · rw [← hcorrect]
    exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete
