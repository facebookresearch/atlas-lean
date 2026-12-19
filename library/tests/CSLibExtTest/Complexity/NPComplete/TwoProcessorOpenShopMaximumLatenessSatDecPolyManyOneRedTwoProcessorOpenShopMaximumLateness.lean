/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLatenessSatDecPolyManyOneRedTwoProcessorOpenShopMaximumLateness

/-! # Tests for the reduction from SAT to two-machine open-shop maximum lateness -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLateness

open Cslib.CookLevin Cslib.Logic.LegacyPL

private def satisfiable : CNF := [[(0, true), (1, false)], [(1, true)]]

private def unsatisfiable : CNF := [[(0, true)], [(0, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    twoProcessorOpenShopMaximumLatenessDec (f (encodeCNF satisfiable)) = true ∧
    twoProcessorOpenShopMaximumLatenessDec (f (encodeCNF unsatisfiable)) = false ∧
    twoProcessorOpenShopMaximumLatenessDec (f []) = false := by
  obtain ⟨f, hpoly, h⟩ := satDec_polyManyOneRed_twoProcessorOpenShopMaximumLateness
  refine ⟨f, hpoly, ?_, ?_, ?_⟩
  · rw [← h, satDec, ite_eq_left]
    refine ⟨satisfiable, rfl, fun _ => true, ?_⟩
    intro C hc
    have hc' : C = [(0, true), (1, false)] ∨ C = [(1, true)] := by
      simpa [satisfiable] using hc
    rcases hc' with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← h, satDec, ite_eq_right]
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    obtain ⟨x, b, hb, he⟩ := hv [(0, true)] (by simp [unsatisfiable])
    obtain ⟨y, c, hc, hf⟩ := hv [(0, false)] (by simp [unsatisfiable])
    simp only [List.mem_singleton, Prod.mk.injEq] at hb hc
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨rfl, rfl⟩ := hc
    simp [he] at hf
  · rw [← h, satDec, ite_eq_right]
    rintro ⟨φ, he, _⟩
    have hl := congrArg List.length he
    simp [encodeCNF_length] at hl

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLateness
