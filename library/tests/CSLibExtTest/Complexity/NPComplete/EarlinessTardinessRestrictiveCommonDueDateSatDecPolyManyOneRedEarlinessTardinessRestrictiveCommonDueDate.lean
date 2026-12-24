/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDateSatDecPolyManyOneRedEarlinessTardinessRestrictiveCommonDueDate

/-!
# Acceptance and rejection under the scheduling reduction

The same polynomial-time map sends a satisfiable formula to a yes-instance and
sends a contradictory formula and a truncated encoding to no-instances.
-/

namespace CSLibExtTest.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDate

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDate

private def satisfiable : CNF := [[(2, false), (5, true)], [(2, true), (5, true)]]

private def contradictory : CNF := [[(2, false)], [(2, true)], [(5, true)]]

private theorem sat_yes : satDec (encodeCNF satisfiable) = true := by
  classical
  have h : IsSATEncoded (encodeCNF satisfiable) := by
    refine ⟨satisfiable, rfl, fun _ => true, ?_⟩
    intro c hc
    have hm : (5, true) ∈ c := by
      simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp
    exact ⟨5, true, hm, rfl⟩
  simp [satDec, SATLang, h]

private theorem sat_no : satDec (encodeCNF contradictory) = false := by
  classical
  have h : ¬ IsSATEncoded (encodeCNF contradictory) := by
    rintro ⟨φ, hφ, hsat⟩
    have he := encodeCNF_injective hφ
    subst φ
    obtain ⟨v, hv⟩ := hsat
    have hfalse := hv [(2, false)] (by simp [contradictory])
    have htrue := hv [(2, true)] (by simp [contradictory])
    simp only [List.mem_singleton, Prod.mk.injEq] at hfalse htrue
    obtain ⟨_, _, ⟨rfl, rfl⟩, hf⟩ := hfalse
    obtain ⟨_, _, ⟨rfl, rfl⟩, ht⟩ := htrue
    simp_all
  simp [satDec, SATLang, h]

private theorem sat_truncated : satDec [true] = false := by
  classical
  have h : ¬ IsSATEncoded [true] := by
    rintro ⟨φ, he, _⟩
    have hd := decodeCNF_encodeCNF φ
    rw [he] at hd
    simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
  simp [satDec, SATLang, h]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    earlinessTardinessRestrictiveCommonDueDateDec (f (encodeCNF satisfiable)) = true ∧
    earlinessTardinessRestrictiveCommonDueDateDec (f (encodeCNF contradictory)) = false ∧
    earlinessTardinessRestrictiveCommonDueDateDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_earlinessTardinessRestrictiveCommonDueDate
  exact ⟨f, hf, (h _).symm.trans sat_yes, (h _).symm.trans sat_no,
    (h _).symm.trans sat_truncated⟩

end CSLibExtTest.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDate
