/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaxSatSatDecPolyManyOneRedMaxSat
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT to MAXIMUM SATISFIABILITY reduction

A single polynomial-time map must accept a satisfiable two-variable formula and reject
contradictory unit clauses, an empty clause, and a malformed bitstring. The empty conjunction
is also accepted. These consequences exercise both parts of the reduction theorem.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MaxSat

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    maxSatDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    maxSatDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    maxSatDec (f (encodeCNF [[]])) = false ∧
    maxSatDec (f []) = false ∧
    maxSatDec (f (encodeCNF [])) = true := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_maxSat
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have ht := hv [(0, true)] (by simp)
    have hf := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
    obtain ⟨x, b, ⟨rfl, rfl⟩, ht⟩ := ht
    obtain ⟨x, b, ⟨rfl, rfl⟩, hf⟩ := hf
    exact Bool.noConfusion (ht.symm.trans hf)
  · rw [← h, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
