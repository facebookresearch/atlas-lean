/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LongestDirectedPathSatDecPolyManyOneRedLongestDirectedPath
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Decision preservation for the longest directed path reduction

A satisfiable formula, a contradictory formula, and a malformed SAT encoding exercise
the reduction on both decision outcomes.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace LongestDirectedPathSatDecPolyManyOneRedLongestDirectedPath

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.LongestDirectedPath
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

private def satisfiable : CNF := [[(0, true), (1, false)], [(1, true)]]

private def contradictory : CNF := [[(0, true)], [(0, false)]]

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    longestDirectedPathDec (f (encodeCNF satisfiable)) = true ∧
    longestDirectedPathDec (f (encodeCNF contradictory)) = false ∧
    longestDirectedPathDec (f [true]) = false := by
  obtain ⟨f, hp, h⟩ := satDec_polyManyOneRed_longestDirectedPath
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, fun c hc => ?_⟩
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨σ, hσ⟩
    obtain ⟨x, b, hb, hxb⟩ := hσ [(0, true)] (by simp [contradictory])
    obtain ⟨y, c, hc, hyc⟩ := hσ [(0, false)] (by simp [contradictory])
    simp_all
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end LongestDirectedPathSatDecPolyManyOneRedLongestDirectedPath
end CSLibExtTest.Complexity.NPComplete
