/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.QuadraticCongruencesHardness
import CSLibExt.Complexity.NPComplete.QuadraticCongruencesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the QUADRATIC CONGRUENCES hardness reduction

Check NP-completeness assembly with `quadraticCongruences_mem_NP`, and check that the reduction
map preserves answers on a single-literal satisfiable formula, the empty formula, a formula
containing an empty clause, a contradictory two-clause formula, and every malformed SAT encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.QuadraticCongruencesHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.QuadraticCongruences

example : Cslib.Complexity.NPComplete quadraticCongruencesDec :=
  ⟨quadraticCongruences_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_quadraticCongruences⟩

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    quadraticCongruencesDec (f (encodeCNF [])) = true ∧
    quadraticCongruencesDec (f (encodeCNF [[(0, true)]])) = true ∧
    quadraticCongruencesDec (f (encodeCNF [[]])) = false ∧
    quadraticCongruencesDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    ∀ x, decodeCNF x = none → quadraticCongruencesDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_quadraticCongruences
  refine ⟨f, hf, ?_, ?_, ?_, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, fun c hc => ?_⟩
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨0, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨k₁, b₁, hl₁, he₁⟩ := hv [(0, true)] (by simp)
    obtain ⟨k₂, b₂, hl₂, he₂⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hl₁ hl₂
    rcases hl₁ with ⟨rfl, rfl⟩
    rcases hl₂ with ⟨rfl, rfl⟩
    simp [he₁] at he₂

end CSLibExtTest.Complexity.NPComplete.QuadraticCongruencesHardness
