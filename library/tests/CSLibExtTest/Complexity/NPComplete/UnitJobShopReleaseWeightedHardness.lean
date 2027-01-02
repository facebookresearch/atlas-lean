/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitJobShopReleaseWeightedHardness
import CSLibExt.Complexity.NPComplete.UnitJobShopReleaseWeightedUnitJobShopReleaseWeightedMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the J2|p_ij=1;r_j|Σw_jC_j hardness reduction

Assemble NP-completeness from `unitJobShopReleaseWeighted_mem_NP` and the reduction, and check that
the reduction map accepts the empty formula and a one-literal formula, and rejects a formula with
an empty clause, a contradictory pair of unit clauses, and every malformed SAT encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitJobShopReleaseWeightedHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.UnitJobShopReleaseWeighted

example : Cslib.Complexity.NPComplete unitJobShopReleaseWeightedDec :=
  ⟨unitJobShopReleaseWeighted_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unitJobShopReleaseWeighted⟩

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    unitJobShopReleaseWeightedDec (f (encodeCNF [])) = true ∧
    unitJobShopReleaseWeightedDec (f (encodeCNF [[(0, true)]])) = true ∧
    unitJobShopReleaseWeightedDec (f (encodeCNF [[]])) = false ∧
    unitJobShopReleaseWeightedDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    ∀ x, decodeCNF x = none → unitJobShopReleaseWeightedDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_unitJobShopReleaseWeighted
  refine ⟨f, hf, ?_, ?_, ?_, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, fun c hc => ?_⟩
    rw [List.mem_singleton] at hc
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

end CSLibExtTest.Complexity.NPComplete.UnitJobShopReleaseWeightedHardness
