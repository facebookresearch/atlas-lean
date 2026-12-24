/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetPerfect

/-! # SAT to DOMINATING SET on perfect graphs: a satisfiable, an unsatisfiable and an empty input -/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPerfect

open Cslib.CookLevin
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    dominatingSetPerfectDec (f (encodeCNF [[(17, true), (23, false)], [(23, true)]])) = true ∧
    dominatingSetPerfectDec (f (encodeCNF [[(17, true)], [(17, false)]])) = false ∧
    dominatingSetPerfectDec (f []) = false := by
  obtain ⟨f, hf, heq⟩ := satDec_polyManyOneRed_dominatingSetPerfect
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← heq]
    have h : IsSATEncoded (encodeCNF [[(17, true), (23, false)], [(23, true)]]) := by
      refine ⟨_, rfl, fun _ => true, ?_⟩
      intro c hc
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨17, true, by simp⟩
      · exact ⟨23, true, by simp⟩
    simp [satDec, SATLang, h]
  · rw [← heq]
    have h : ¬ IsSATEncoded (encodeCNF [[(17, true)], [(17, false)]]) := by
      rintro ⟨φ, hφ, v, hv⟩
      have he := encodeCNF_injective hφ
      subst φ
      · obtain ⟨x, b, hb, hvb⟩ := hv [(17, true)] (by simp)
        obtain ⟨y, c, hc, hvc⟩ := hv [(17, false)] (by simp)
        simp at hb hc
        obtain ⟨rfl, rfl⟩ := hb
        obtain ⟨rfl, rfl⟩ := hc
        rw [hvb] at hvc
        contradiction
    simp [satDec, SATLang, h]
  · rw [← heq]
    have h : ¬ IsSATEncoded [] := by
      rintro ⟨φ, hφ, -⟩
      have hd := congrArg decodeCNF hφ
      rw [decodeCNF_encodeCNF] at hd
      change some φ = none at hd
      contradiction
    simp [satDec, SATLang, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPerfect
