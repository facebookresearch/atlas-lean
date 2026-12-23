/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TotalColoring
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT instances reduced to TOTAL COLORING

The same reduction accepts a satisfiable formula with two variables and
rejects both a pair of contradictory unit clauses and a truncated input.
-/

namespace CSLibExtTest.Complexity.NPComplete.TotalColoring

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.TotalColoring

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    totalColoringDec (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    totalColoringDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    totalColoringDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_totalColoring
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun i => i == 1, ?_⟩
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨1, true, by simp, rfl⟩
    · exact ⟨0, false, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨a, ha⟩
    obtain ⟨i, b, hi, h₀⟩ := ha [(0, true)] (by simp)
    obtain ⟨j, d, hj, h₁⟩ := ha [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hi hj
    obtain ⟨rfl, rfl⟩ := hi
    obtain ⟨rfl, rfl⟩ := hj
    simp_all
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.TotalColoring
