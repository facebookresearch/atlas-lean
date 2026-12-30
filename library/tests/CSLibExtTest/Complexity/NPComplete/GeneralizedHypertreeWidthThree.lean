/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GeneralizedHypertreeWidthThree

/-!
# SAT to generalized hypertree width at most three: tests

One polynomial-time map preserves acceptance for a satisfiable formula, an unsatisfiable
formula, and a malformed SAT encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.GeneralizedHypertreeWidthThree

open Cslib.CookLevin Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.GeneralizedHypertreeWidthThree

private def satisfiable : CNF := [[(0, true), (1, false)], [(0, false)]]

private def unsatisfiable : CNF := [[(0, true), (1, true)], [(0, false)], [(1, false)]]

private theorem sat_true : satDec (encodeCNF satisfiable) = true := by
  have hs : encodeCNF satisfiable ∈ SATLang := by
    refine ⟨satisfiable, rfl, fun _ => false, ?_⟩
    intro c hc
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨1, false, by simp, rfl⟩
    · exact ⟨0, false, by simp, rfl⟩
  simp [satDec, hs]

private theorem sat_false : satDec (encodeCNF unsatisfiable) = false := by
  have hs : encodeCNF unsatisfiable ∉ SATLang := by
    rintro ⟨f, he, σ, hσ⟩
    have hf := encodeCNF_injective he
    subst f
    obtain ⟨x, b, hm, hb⟩ := hσ [(0, false)] (by simp [unsatisfiable])
    obtain ⟨y, d, hn, hd⟩ := hσ [(1, false)] (by simp [unsatisfiable])
    obtain ⟨z, t, ho, ht⟩ := hσ [(0, true), (1, true)] (by simp [unsatisfiable])
    simp only [List.mem_singleton, Prod.mk.injEq] at hm hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨rfl, rfl⟩ := hn
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hb] at ht
    · simp [hd] at ht
  simp [satDec, hs]

private theorem sat_malformed : satDec [] = false := by
  have hs : ([] : List Bool) ∉ SATLang := by
    rintro ⟨f, hf, -⟩
    have hd := decodeCNF_encodeCNF f
    rw [hf] at hd
    have : decodeCNF [] = none := by decide
    simp [this] at hd
  simp [satDec, hs]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    generalizedHypertreeWidthThreeDec (f (encodeCNF satisfiable)) = true ∧
    generalizedHypertreeWidthThreeDec (f (encodeCNF unsatisfiable)) = false ∧
    generalizedHypertreeWidthThreeDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_generalizedHypertreeWidthThree
  exact ⟨f, hf, (h _).symm.trans sat_true, (h _).symm.trans sat_false,
    (h _).symm.trans sat_malformed⟩

end CSLibExtTest.Complexity.NPComplete.GeneralizedHypertreeWidthThree
