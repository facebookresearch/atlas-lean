/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LambekCalculusDerivability

/-!
# SAT instances under the reduction to Lambek derivability
-/

namespace CSLibExtTest.Complexity.NPComplete.LambekCalculusDerivability

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.LambekCalculusDerivability

-- A single reduction distinguishes consistent unit clauses from contradictory ones.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    lambekCalculusDerivabilityDec (f (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
    lambekCalculusDerivabilityDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false := by
  classical
  obtain ⟨f, hpoly, hf⟩ := satDec_polyManyOneRed_lambekCalculusDerivability
  refine ⟨f, hpoly, ?_, ?_⟩ <;> rw [← hf]
  · suffices h : IsSATEncoded (encodeCNF [[(0, true)], [(1, false)]]) by
      simp [satDec, SATLang, h]
    refine ⟨_, rfl, fun j => decide (j = 0), ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by decide, rfl⟩
    · exact ⟨1, false, by decide, rfl⟩
  · suffices h : ¬ IsSATEncoded (encodeCNF [[(0, true)], [(0, false)]]) by
      simp [satDec, SATLang, h]
    rintro ⟨φ, hφ, v, hv⟩
    obtain rfl := encodeCNF_injective hφ
    obtain ⟨i, b, hb, hp⟩ := hv [(0, true)] (by simp)
    obtain ⟨j, d, hd, hn⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hb hd
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨rfl, rfl⟩ := hd
    simp [hp] at hn

end CSLibExtTest.Complexity.NPComplete.LambekCalculusDerivability
