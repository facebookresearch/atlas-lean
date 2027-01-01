/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.AchromaticNumberTreesHardness

/-! # Tests for the reduction to ACHROMATIC NUMBER OF TREES -/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.AchromaticNumberTrees

example : Cslib.Complexity.PolyManyOneRed satDec achromaticNumberTreesDec :=
  satDec_polyManyOneRed_achromaticNumberTrees

-- The empty conjunction, an empty clause and a malformed input under the same map.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    achromaticNumberTreesDec (f (encodeCNF [])) = true ∧
    achromaticNumberTreesDec (f (encodeCNF [[]])) = false ∧
    achromaticNumberTreesDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_achromaticNumberTrees
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · have hy : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
    rw [← h, satDec, ite_eq_left hy]
  · have hn : encodeCNF [[]] ∉ SATLang := by
      rintro ⟨φ, he, hs⟩
      have := encodeCNF_injective he
      subst φ
      simp [CNFSat] at hs
    rw [← h, satDec, ite_eq_right hn]
  · have hn : [] ∉ SATLang := by
      rintro ⟨φ, he, _⟩
      simp [encodeCNF] at he
    rw [← h, satDec, ite_eq_right hn]
