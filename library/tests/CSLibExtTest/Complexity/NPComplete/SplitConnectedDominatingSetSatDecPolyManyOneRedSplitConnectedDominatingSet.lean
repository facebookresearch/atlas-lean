/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SplitConnectedDominatingSetSatDecPolyManyOneRedSplitConnectedDominatingSet

open MetaMathlibExt.Complexity.NPComplete.SplitConnectedDominatingSet

open Cslib.CookLevin Cslib.Logic.LegacyPL

-- One polynomial-time map must distinguish a satisfiable formula from contradictory
-- unit clauses and reject a truncated encoding.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    splitConnectedDominatingSetDec
      (f (encodeCNF [[(2, true), (3, false)], [(3, true)]])) = true ∧
    splitConnectedDominatingSetDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    splitConnectedDominatingSetDec (f [true]) = false := by
  classical
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_splitConnectedDominatingSet
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he, satDec, ite_eq_left]
    refine ⟨_, rfl, fun _ => true, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨2, true, by simp, rfl⟩
    · exact ⟨3, true, by simp, rfl⟩
  · rw [← he, satDec, ite_eq_right]
    rintro ⟨φ, hφ, v, hv⟩
    obtain rfl := encodeCNF_injective hφ
    have hp := hv [(2, true)] (by simp)
    have hn := hv [(2, false)] (by simp)
    simp at hp hn
    simp_all
  · rw [← he, satDec, ite_eq_right]
    rintro ⟨φ, hφ, _⟩
    have h := (decodeCNF_eq_some_iff [true] φ).mpr hφ.symm
    change none = some φ at h
    contradiction
