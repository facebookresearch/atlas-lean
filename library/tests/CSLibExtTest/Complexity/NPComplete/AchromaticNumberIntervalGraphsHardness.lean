/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphsHardness
import CSLibExt.Complexity.NPComplete.NumericalMatchingWithTargetSums

/-! # Tests for the interval graph reduction -/

open Cslib.CookLevin
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphs
open MetaMathlibExt.Complexity.NPComplete.NumericalMatchingWithTargetSums

private theorem accepts_empty : satDec (encodeCNF []) = true := by
  have h : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
  exact ite_eq_left h

-- Distinguish the empty formula, an empty clause, and a truncated encoding.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    achromaticNumberIntervalGraphsDec (f (encodeCNF [])) = true ∧
    achromaticNumberIntervalGraphsDec (f (encodeCNF [[]])) = false ∧
    achromaticNumberIntervalGraphsDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_achromaticNumberIntervalGraphs
  refine ⟨f, hf, (h _).symm.trans accepts_empty, (h _).symm.trans ?_, (h _).symm.trans ?_⟩
  · have hn : ¬ IsSATEncoded (encodeCNF [[]]) := by
      rintro ⟨φ, he, hv⟩
      have heq := encodeCNF_injective he
      subst φ
      simp [CNFSat] at hv
    simp [satDec, SATLang, hn]
  · have hn : ¬ IsSATEncoded [] := by
      rintro ⟨φ, he, -⟩
      have hd : decodeCNF [] = none := rfl
      rw [← he, decodeCNF_encodeCNF] at hd
      contradiction
    simp [satDec, SATLang, hn]

-- The intermediate matching on a yes-input has a solution within the unary expansion bound.
example : ∃ a : NumericalMatchingWithTargetSumsInstance,
    (∀ v ∈ a.1 ++ a.2.1 ++ a.2.2, v ≤ 128 * (a.1.length + 1) ^ 2) ∧
      NumericalMatchingWithTargetSumsFeasible a := by
  obtain ⟨f, _, h⟩ := satToBoundedMatching
  obtain ⟨-, -, hb, hc⟩ := h (encodeCNF [])
  exact ⟨_, hb, hc.mp accepts_empty⟩
