/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UetUctScheduling
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # SAT yes-instances and no-instances under the scheduling reduction -/

namespace CSLibExtTest.Complexity.NPComplete.UetUctScheduling

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.UetUctScheduling

private def consistent : CNF := [[(0, true), (1, true)], [(0, false)], [(1, true)]]

private def contradictory : CNF := [[(0, true)], [(0, false)]]

private theorem consistent_sat : CNFSat consistent := by
  refine ⟨fun n => decide (n = 1), ?_⟩
  intro c hc
  simp only [consistent, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨1, true, by decide, rfl⟩
  · exact ⟨0, false, by decide, rfl⟩
  · exact ⟨1, true, by decide, rfl⟩

private theorem contradictory_unsat : ¬ CNFSat contradictory := by
  rintro ⟨v, hv⟩
  obtain ⟨x, b, hm, he⟩ := hv [(0, true)] (by simp [contradictory])
  obtain ⟨y, c, hn, hf⟩ := hv [(0, false)] (by simp [contradictory])
  simp only [List.mem_singleton, Prod.mk.injEq] at hm hn
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨rfl, rfl⟩ := hn
  rw [he] at hf
  contradiction

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    uetUctSchedulingDec (f (encodeCNF consistent)) = true ∧
    uetUctSchedulingDec (f (encodeCNF contradictory)) = false ∧
    uetUctSchedulingDec (f []) = false := by
  obtain ⟨f, hpoly, hf⟩ := satDec_polyManyOneRed_uetUctScheduling
  refine ⟨f, hpoly, ?_, ?_, ?_⟩
  · exact (hf _).symm.trans ((satDec_encodeCNF _).mpr consistent_sat)
  · rw [← hf]
    exact Bool.eq_false_iff.mpr ((satDec_encodeCNF _).not.mpr contradictory_unsat)
  · rw [← hf]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.UetUctScheduling
