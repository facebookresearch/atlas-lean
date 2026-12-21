/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SerialBatchingReleaseCompletionSatDecPolyManyOneRedSerialBatchingReleaseCompletion
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Decision preservation for SAT to serial batching -/

open MetaMathlibExt.Complexity.NPComplete.SerialBatchingReleaseCompletion
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      serialBatchingReleaseCompletionDec (f (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
      serialBatchingReleaseCompletionDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      serialBatchingReleaseCompletionDec (f [true]) = false := by
  obtain ⟨f, hp, hc⟩ := satDec_polyManyOneRed_serialBatchingReleaseCompletion
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← hc, satDec_encodeCNF]
    refine ⟨fun j => j == 0, ?_⟩
    intro c h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, false, by simp, rfl⟩
  · rw [← hc, Bool.eq_false_iff]
    intro hs
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hs
    obtain ⟨a, x, ha, hx⟩ := hv [(0, true)] (by simp)
    obtain ⟨b, y, hb, hy⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at ha hb
    obtain ⟨rfl, rfl⟩ := ha
    obtain ⟨rfl, rfl⟩ := hb
    exact Bool.noConfusion (hx.symm.trans hy)
  · rw [← hc]
    exact satDec_of_decodeCNF_eq_none rfl
