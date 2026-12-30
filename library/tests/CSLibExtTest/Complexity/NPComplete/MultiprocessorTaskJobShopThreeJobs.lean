/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobs

/-!
# Tests for the SAT reduction to three-job multiprocessor-task job shop

One reduction witness accepts a satisfiable two-clause formula and rejects both
an inconsistent two-clause formula and a truncated encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobs

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobs

private def yesFormula : CNF := [[(1, true), (2, false)], [(1, false), (2, true)]]

private def noFormula : CNF := [[(1, true)], [(1, false)]]

private theorem yes_mem : encodeCNF yesFormula ∈ SATLang := by
  refine ⟨yesFormula, rfl, fun _ => true, ?_⟩
  intro C h
  simp [yesFormula] at h
  rcases h with rfl | rfl
  · exact ⟨1, true, by simp, rfl⟩
  · exact ⟨2, true, by simp, rfl⟩

private theorem no_not_mem : encodeCNF noFormula ∉ SATLang := by
  rintro ⟨φ, he, hφ⟩
  have e := encodeCNF_injective he
  subst φ
  obtain ⟨v, hv⟩ := hφ
  obtain ⟨x, b, hx, h₁⟩ := hv [(1, true)] (by simp [noFormula])
  obtain ⟨y, c, hy, h₂⟩ := hv [(1, false)] (by simp [noFormula])
  simp at hx hy
  obtain ⟨rfl, rfl⟩ := hx
  obtain ⟨rfl, rfl⟩ := hy
  simp [h₁] at h₂

private theorem truncated_not_mem : [true] ∉ SATLang := by
  rintro ⟨φ, he, _⟩
  have hd := decodeCNF_eq_some_iff [true] φ |>.2 he.symm
  have hn : decodeCNF [true] = none := rfl
  rw [hn] at hd
  contradiction

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    multiprocessorTaskJobShopThreeJobsDec (f (encodeCNF yesFormula)) = true ∧
    multiprocessorTaskJobShopThreeJobsDec (f (encodeCNF noFormula)) = false ∧
    multiprocessorTaskJobShopThreeJobsDec (f [true]) = false := by
  obtain ⟨f, hpoly, hf⟩ := satDec_polyManyOneRed_multiprocessorTaskJobShopThreeJobs
  refine ⟨f, hpoly, ?_, ?_, ?_⟩
  · simpa [satDec, yes_mem] using (hf (encodeCNF yesFormula)).symm
  · simpa [satDec, no_not_mem] using (hf (encodeCNF noFormula)).symm
  · simpa [satDec, truncated_not_mem] using (hf [true]).symm

end CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobs
