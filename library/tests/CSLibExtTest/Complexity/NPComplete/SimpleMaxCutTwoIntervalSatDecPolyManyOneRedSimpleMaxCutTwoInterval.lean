/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  CSLibExt.Complexity.NPComplete.SimpleMaxCutTwoIntervalSatDecPolyManyOneRedSimpleMaxCutTwoInterval
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Decision preservation for SAT to SIMPLE MAX CUT on 2-interval graphs

A single polynomial-time map sends an exclusive-or formula to a yes-instance and both a
contradiction and a truncated encoding to no-instances.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace SimpleMaxCutTwoIntervalSatDecPolyManyOneRedSimpleMaxCutTwoInterval

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoInterval

private def satisfiable : CNF := [[(0, true), (1, true)], [(0, false), (1, false)]]

private def contradictory : CNF := [[(0, true), (1, true)], [(0, false)], [(1, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    simpleMaxCutTwoIntervalDec (f (encodeCNF satisfiable)) = true ∧
    simpleMaxCutTwoIntervalDec (f (encodeCNF contradictory)) = false ∧
    simpleMaxCutTwoIntervalDec (f [true, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_simpleMaxCutTwoInterval
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun v => v == 0, fun c hc => ?_⟩
    simp [satisfiable] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by decide, by decide⟩
    · exact ⟨1, false, by decide, by decide⟩
  · rw [← h, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hx, htrue⟩ := hv [(0, true), (1, true)] (by simp [contradictory])
    obtain ⟨y, d, hy, hzero⟩ := hv [(0, false)] (by simp [contradictory])
    obtain ⟨z, e, hz, hone⟩ := hv [(1, false)] (by simp [contradictory])
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx hy hz
    obtain ⟨rfl, rfl⟩ := hy
    obtain ⟨rfl, rfl⟩ := hz
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hzero] at htrue
    · simp [hone] at htrue
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end SimpleMaxCutTwoIntervalSatDecPolyManyOneRedSimpleMaxCutTwoInterval
end CSLibExtTest.Complexity.NPComplete
