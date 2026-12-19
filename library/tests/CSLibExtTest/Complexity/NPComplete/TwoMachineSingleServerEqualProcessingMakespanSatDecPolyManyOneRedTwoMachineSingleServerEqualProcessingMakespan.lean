/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerEqualProcessingMakespanSatDecPolyManyOneRedTwoMachineSingleServerEqualProcessingMakespan
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerEqualProcessingMakespan

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)

example :
    ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
      twoMachineSingleServerEqualProcessingMakespanDec (f (encodeCNF [[(1, true)]])) = true ∧
      twoMachineSingleServerEqualProcessingMakespanDec
        (f (encodeCNF [[(1, true)], [(1, false)]])) = false ∧
      twoMachineSingleServerEqualProcessingMakespanDec (f [true]) = false := by
  obtain ⟨f, hpoly, hcorrect⟩ := satDec_polyManyOneRed_twoMachineSingleServerEqualProcessingMakespan
  refine ⟨f, hpoly, ?_, ?_, ?_⟩
  · rw [← hcorrect, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro c hc
    simp only [List.mem_singleton] at hc
    subst c
    exact ⟨1, true, by simp, rfl⟩
  · rw [← hcorrect, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp h
    obtain ⟨x, b, hb, he⟩ := hv [(1, true)] (by simp)
    obtain ⟨y, c, hc, hf⟩ := hv [(1, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hb hc
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨rfl, rfl⟩ := hc
    cases he.symm.trans hf
  · rw [← hcorrect, satDec, ite_eq_right]
    intro h
    obtain ⟨φ, he, _⟩ := h
    have hd := (decodeCNF_eq_some_iff [true] φ).2 he.symm
    cases hd

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerEqualProcessingMakespan
