/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CoveringPointsByLinesHardness
import CSLibExt.Complexity.NPComplete.CoveringPointsByLinesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the SAT reduction to COVERING POINTS BY LINES

Tests in this file:
1. Type check of `satDec_polyManyOneRed_coveringPointsByLines`.
2. Combination with `coveringPointsByLines_mem_NP` into `Cslib.Complexity.NPComplete`.
3. Decision preservation on the empty conjunction, an empty clause, a satisfiable unit clause,
   a pair of contradictory unit clauses, and every undecodable bit string.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringPointsByLines

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : Cslib.Complexity.PolyManyOneRed satDec coveringPointsByLinesDec :=
  satDec_polyManyOneRed_coveringPointsByLines

example : Cslib.Complexity.NPComplete coveringPointsByLinesDec :=
  ⟨coveringPointsByLines_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_coveringPointsByLines⟩

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    coveringPointsByLinesDec (f (encodeCNF [])) = true ∧
    coveringPointsByLinesDec (f (encodeCNF [[]])) = false ∧
    coveringPointsByLinesDec (f (encodeCNF [[(0, true)]])) = true ∧
    coveringPointsByLinesDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    ∀ x, decodeCNF x = none → coveringPointsByLinesDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_coveringPointsByLines
  refine ⟨f, hf, ?_, ?_, ?_, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, fun _ hC => by simp at hC⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨_, hs⟩
    obtain ⟨_, _, hl, -⟩ := hs [] (by simp)
    exact List.not_mem_nil hl
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, fun C hC => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    subst hC
    exact ⟨0, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hs⟩
    obtain ⟨x₁, b₁, h₁, hv₁⟩ := hs [(0, true)] (by simp)
    obtain ⟨x₂, b₂, h₂, hv₂⟩ := hs [(0, false)] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩
    rcases h₂ with ⟨rfl, rfl⟩
    rw [hv₁] at hv₂
    exact Bool.noConfusion hv₂

end MetaMathlibExt.Complexity.NPComplete.CoveringPointsByLines
