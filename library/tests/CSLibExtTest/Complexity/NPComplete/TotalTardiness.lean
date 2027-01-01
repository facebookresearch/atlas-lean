/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TotalTardiness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the TOTAL TARDINESS reduction

The reduction and NP membership give NP-completeness. A single reduction map preserves
the answers on a satisfiable formula, an unsatisfiable formula, and a malformed string.
-/

namespace CSLibExtTest.Complexity.NPComplete.TotalTardiness

open MetaMathlibExt.Complexity.NPComplete.TotalTardiness
open Cslib.Complexity Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

example : NPComplete totalTardinessDec := by
  refine ⟨totalTardiness_mem_NP, fun _ h => ?_⟩
  exact (Cslib.Complexity.CookLevin.Hardness.satDec_npHard _ h).trans
    satDec_polyManyOneRed_totalTardiness

private def satisfiableInput : CNF := [[(0, false)], [(0, true), (1, true)]]

private def unsatisfiableInput : CNF := [[(1, false)]] ++ satisfiableInput

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    totalTardinessDec (f (encodeCNF satisfiableInput)) = true ∧
    totalTardinessDec (f (encodeCNF unsatisfiableInput)) = false ∧
    totalTardinessDec (f []) = false := by
  obtain ⟨f, hf, preserves⟩ := satDec_polyManyOneRed_totalTardiness
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← preserves, satDec_encodeCNF]
    refine ⟨fun i => decide (i = 1), fun c hc => ?_⟩
    simp only [satisfiableInput, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, false, by decide, by decide⟩
    · exact ⟨1, true, by decide, by decide⟩
  · rw [← preserves, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have forcesFalse (i : ℕ) (hi : [(i, false)] ∈ unsatisfiableInput) : v i = false := by
      obtain ⟨j, b, hj, hb⟩ := hv _ hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      exact hb
    have h₀ := forcesFalse 0 (by decide)
    have h₁ := forcesFalse 1 (by decide)
    obtain ⟨i, b, hi, hb⟩ := hv [(0, true), (1, true)] (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  · rw [← preserves]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.TotalTardiness
