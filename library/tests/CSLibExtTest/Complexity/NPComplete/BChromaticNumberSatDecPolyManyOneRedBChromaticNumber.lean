/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BChromaticNumberSatDecPolyManyOneRedBChromaticNumber
import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete.BChromaticNumberSatDecPolyManyOneRedBChromaticNumber

open MetaMathlibExt.Complexity.NPComplete.BChromaticNumber
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

private def yesFormula : CNF := [[(0, true)], [(0, false), (1, true)]]
private def noFormula : CNF := yesFormula ++ [[(1, false)]]

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    bChromaticNumberDec (f (encodeCNF yesFormula)) = true ∧
    bChromaticNumberDec (f (encodeCNF noFormula)) = false ∧
    bChromaticNumberDec (f []) = false := by
  obtain ⟨f, htime, hf⟩ := satDec_polyManyOneRed_bChromaticNumber
  refine ⟨f, htime, ?_, ?_, ?_⟩
  · rw [← hf, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro clause hclause
    simp only [yesFormula, List.mem_cons, List.not_mem_nil, or_false] at hclause
    rcases hclause with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← hf, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp h
    have hunit (x : ℕ) (b : Bool) (hm : [(x, b)] ∈ noFormula) : v x = b := by
      obtain ⟨y, d, hy, hval⟩ := hv _ hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hy)
      exact hval
    have hv₀ := hunit 0 true (by simp [noFormula, yesFormula])
    have hv₁ := hunit 1 false (by simp [noFormula])
    have h₁ := hv [(0, false), (1, true)] (by simp [noFormula, yesFormula])
    obtain ⟨x, b, hmem, hvalue⟩ := h₁
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hv₀] at hvalue
    · simp [hv₁] at hvalue
  · rw [← hf]
    have h : [] ∉ SATLang := by
      rintro ⟨φ, he, -⟩
      have hn := encodeCNF_length φ
      rw [he, List.length_nil] at hn
      omega
    simp [satDec, h]

end CSLibExtTest.Complexity.NPComplete.BChromaticNumberSatDecPolyManyOneRedBChromaticNumber
