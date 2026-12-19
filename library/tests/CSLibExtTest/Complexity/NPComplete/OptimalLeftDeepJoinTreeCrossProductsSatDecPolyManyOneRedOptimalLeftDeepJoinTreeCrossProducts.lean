/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProductsSatDecPolyManyOneRedOptimalLeftDeepJoinTreeCrossProducts

/-!
# Tests for the reduction from SAT to optimal left-deep join trees

One polynomial-time map must distinguish satisfiable and contradictory formulas
and reject an incomplete encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProducts

open Cslib.CookLevin

private theorem accepted (x : List Bool) : satDec x = true ↔ IsSATEncoded x := by
  unfold satDec
  split
  · next h => exact iff_of_true rfl h
  · next h => exact iff_of_false (by decide) h

private theorem encoded (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  rw [accepted]
  constructor
  · rintro ⟨ψ, he, hs⟩
    exact encodeCNF_injective he ▸ hs
  · exact fun hs => ⟨φ, rfl, hs⟩

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    optimalLeftDeepJoinTreeCrossProductsDec
      (f (encodeCNF [[(3, true), (7, false)], [(3, false)]])) = true ∧
    optimalLeftDeepJoinTreeCrossProductsDec
      (f (encodeCNF [[(3, true)], [(3, false)]])) = false ∧
    optimalLeftDeepJoinTreeCrossProductsDec (f [true]) = false := by
  obtain ⟨f, hpoly, h⟩ := satDec_polyManyOneRed_optimalLeftDeepJoinTreeCrossProducts
  refine ⟨f, hpoly, ?_, ?_, ?_⟩
  · rw [← h, encoded]
    refine ⟨fun _ => false, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨7, false, by simp, rfl⟩
    · exact ⟨3, false, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, Ne, encoded]
    rintro ⟨v, hv⟩
    have h₁ := hv [(3, true)] (by simp)
    have h₂ := hv [(3, false)] (by simp)
    simp at h₁ h₂
    simp [h₁] at h₂
  · rw [← h, Bool.eq_false_iff]
    intro he
    have hm : IsSATEncoded [true] := (accepted _).mp he
    obtain ⟨φ, hφ, _⟩ := hm
    have hd := decodeCNF_encodeCNF φ
    rw [hφ] at hd
    contradiction

end MetaMathlibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProducts
