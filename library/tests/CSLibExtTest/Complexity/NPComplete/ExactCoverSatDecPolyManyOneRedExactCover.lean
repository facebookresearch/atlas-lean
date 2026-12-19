/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ExactCoverSatDecPolyManyOneRedExactCover

/-!
# Tests for the SAT reduction to EXACT COVER
-/

namespace CSLibExtTest

open MetaMathlibExt.Complexity.NPComplete.ExactCover
open Cslib.CookLevin Cslib.Logic.LegacyPL

private theorem satDecision (x : List Bool) :
    satDec x = true ↔ ∃ φ, encodeCNF φ = x ∧ CNFSat φ := by
  classical
  change (if x ∈ SATLang then true else false) = true ↔ x ∈ SATLang
  split <;> simp_all

private theorem satEncoded (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  rw [satDecision]
  exact ⟨fun ⟨_, he, hs⟩ => encodeCNF_injective he ▸ hs, fun hs => ⟨φ, rfl, hs⟩⟩

private theorem satYes : satDec (encodeCNF [[(17, true), (23, false)], [(23, false)]]) =
    true := by
  apply (satEncoded _).2
  refine ⟨fun _ => false, ?_⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨23, false, by decide, rfl⟩

private theorem satNo : satDec (encodeCNF [[(17, true)], [(17, false)]]) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨v, hv⟩ := (satEncoded _).1 h
  have h₁ := hv [(17, true)] (by simp)
  have h₂ := hv [(17, false)] (by simp)
  simp only [List.mem_singleton, Prod.mk.injEq] at h₁ h₂
  obtain ⟨_, _, ⟨rfl, rfl⟩, ht⟩ := h₁
  obtain ⟨_, _, ⟨rfl, rfl⟩, hf⟩ := h₂
  simp_all

private theorem satMalformed : satDec [false, true] = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨φ, hφ, _⟩ := (satDecision _).1 h
  have hd := decodeCNF_encodeCNF φ
  rw [hφ] at hd
  have hb : decodeCNF [false, true] = none := by decide
  rw [hb] at hd
  contradiction

example : ∃ reduce : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime reduce ∧
      exactCoverDec (reduce (encodeCNF [[(17, true), (23, false)], [(23, false)]])) = true ∧
      exactCoverDec (reduce (encodeCNF [[(17, true)], [(17, false)]])) = false ∧
      exactCoverDec (reduce [false, true]) = false := by
  obtain ⟨reduce, hpoly, hcorrect⟩ := satDec_polyManyOneRed_exactCover
  refine ⟨reduce, hpoly, ?_, ?_, ?_⟩
  · rw [← hcorrect, satYes]
  · rw [← hcorrect, satNo]
  · rw [← hcorrect, satMalformed]

end CSLibExtTest
