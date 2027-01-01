/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespanSatDecPolyManyOneRedFiveProcessorTaskSizeMakespan
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to five-processor task scheduling

The same polynomial-time map sends a satisfiable formula to a yes-instance and
both a contradictory formula and a truncated CNF encoding to no-instances.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace FiveProcessorTaskSizeMakespanSatDecPolyManyOneRedFiveProcessorTaskSizeMakespan

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespan

private def satisfiable : CNF := [[(2, true)], [(2, false), (7, false)]]

private def contradictory : CNF := satisfiable ++ [[(7, true)]]

private theorem satisfiable_accepts : satDec (encodeCNF satisfiable) = true := by
  apply (satDec_encodeCNF _).mpr
  refine ⟨fun n => decide (n = 2), ?_⟩
  intro c hc
  simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨2, true, by simp, rfl⟩
  · exact ⟨7, false, by simp, rfl⟩

private theorem contradictory_rejects : satDec (encodeCNF contradictory) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp h
  obtain ⟨a, b, hab, h2⟩ := hv [(2, true)] (by simp [contradictory, satisfiable])
  obtain ⟨c, d, hcd, h7⟩ := hv [(7, true)] (by simp [contradictory])
  simp only [List.mem_singleton, Prod.mk.injEq] at hab hcd
  obtain ⟨rfl, rfl⟩ := hab
  obtain ⟨rfl, rfl⟩ := hcd
  obtain ⟨a, b, hm, hval⟩ := hv [(2, false), (7, false)]
    (by simp [contradictory, satisfiable])
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [h2] at hval
  · simp [h7] at hval

private theorem truncated_rejects : satDec [true, false] = false := by
  classical
  have h : ¬ [true, false] ∈ SATLang := by
    rintro ⟨φ, he, _⟩
    have hp := decodeCNF_encodeCNF φ
    rw [he] at hp
    have hz : decodeCNF [true, false] = none := by decide
    rw [hz] at hp
    contradiction
  simp [satDec, h]

example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      fiveProcessorTaskSizeMakespanDec (f (encodeCNF satisfiable)) = true ∧
      fiveProcessorTaskSizeMakespanDec (f (encodeCNF contradictory)) = false ∧
      fiveProcessorTaskSizeMakespanDec (f [true, false]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_fiveProcessorTaskSizeMakespan
  exact ⟨f, hf, (h _).symm.trans satisfiable_accepts,
    (h _).symm.trans contradictory_rejects, (h _).symm.trans truncated_rejects⟩

end FiveProcessorTaskSizeMakespanSatDecPolyManyOneRedFiveProcessorTaskSizeMakespan
end CSLibExtTest.Complexity.NPComplete
