/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnrelatedMachinesMakespanTwo
import CSLibExt.Computability.Complexity.DenseToBinary

/-! A single scheduling reduction preserves satisfiability, contradiction, and rejection of
undecodable input. -/

namespace CSLibExtTest.Complexity.NPComplete.UnrelatedMachinesMakespanTwo

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.UnrelatedMachinesMakespanTwo

example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
      unrelatedMachinesMakespanTwoDec (f (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
      unrelatedMachinesMakespanTwoDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      unrelatedMachinesMakespanTwoDec (f []) = false := by
  obtain ⟨f, hpoly, hf⟩ := satDec_polyManyOneRed_unrelatedMachinesMakespanTwo
  refine ⟨f, hpoly, (hf _).symm.trans ((satDec_encodeCNF _).mpr ?_), (hf _).symm.trans ?_,
    (hf []).symm.trans (satDec_of_decodeCNF_eq_none rfl)⟩
  · refine ⟨fun i => i == 0, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, false, by simp, rfl⟩
  · apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp ht
    obtain ⟨i, a, hi, ha⟩ := hv [(0, true)] (by simp)
    obtain ⟨j, b, hj, hb⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hi hj
    obtain ⟨rfl, rfl⟩ := hi
    obtain ⟨rfl, rfl⟩ := hj
    exact Bool.noConfusion (ha.symm.trans hb)

end CSLibExtTest.Complexity.NPComplete.UnrelatedMachinesMakespanTwo
