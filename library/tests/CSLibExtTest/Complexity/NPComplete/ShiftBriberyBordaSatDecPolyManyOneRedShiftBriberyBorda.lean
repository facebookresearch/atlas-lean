/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ShiftBriberyBordaSatDecPolyManyOneRedShiftBriberyBorda
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # SAT to SHIFT BRIBERY for Borda on concrete inputs -/

namespace CSLibExtTest.Complexity.NPComplete.ShiftBriberyBordaSatDecPolyManyOneRedShiftBriberyBorda

open MetaMathlibExt.Complexity.NPComplete.ShiftBriberyBorda
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    shiftBriberyBordaDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    shiftBriberyBordaDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    shiftBriberyBordaDec (f [true]) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_shiftBriberyBorda
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← hf, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← hf, Bool.eq_false_iff]
    intro hs
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hs
    obtain ⟨x, b, hx, h₁⟩ := hv [(0, true)] (by simp)
    obtain ⟨y, c, hy, h₂⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hx hy
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl⟩ := hy
    simp [h₁] at h₂
  · rw [← hf]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.ShiftBriberyBordaSatDecPolyManyOneRedShiftBriberyBorda
