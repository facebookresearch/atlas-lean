/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.MaximumCoverageSatDecPolyManyOneRedMaximumCoverage

/-! # Tests for the SAT reduction to MAXIMUM COVERAGE -/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.MaximumCoverage

-- The same polynomial-time map handles both truth values and malformed input.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    maximumCoverageDec (f (encodeCNF [[(3, true), (7, false)], [(3, false)]])) = true ∧
    maximumCoverageDec (f (encodeCNF [[(3, true)], [(3, false)]])) = false ∧
    maximumCoverageDec (f [true, true]) = false := by
  classical
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_maximumCoverage
  refine ⟨f, hp, ?_⟩
  simp only [← hf, satDec, SATLang, Set.mem_ofPred_eq, IsSATEncoded, encodeCNF_injective.eq_iff,
    exists_eq_left]
  have hy : CNFSat [[(3, true), (7, false)], [(3, false)]] := by
    refine ⟨fun _ => false, ?_⟩
    simp
  have hn : ¬CNFSat [[(3, true)], [(3, false)]] := by
    rintro ⟨v, hv⟩
    have ht := hv [(3, true)] (by simp)
    have hf := hv [(3, false)] (by simp)
    simp at ht hf
    simp [ht] at hf
  have hm : ∀ φ, encodeCNF φ ≠ [true, true] := by
    intro φ he
    have : false ∈ encodeCNF φ := by simp [encodeCNF]
    simp [he] at this
  simp [hy, hn, hm]
