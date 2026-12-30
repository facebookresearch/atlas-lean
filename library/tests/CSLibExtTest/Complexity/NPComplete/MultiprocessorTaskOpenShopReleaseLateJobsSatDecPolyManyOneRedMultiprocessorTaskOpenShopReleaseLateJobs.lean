/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobsSatDecPolyManyOneRedMultiprocessorTaskOpenShopReleaseLateJobs
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Satisfiable, contradictory and malformed inputs to the open-shop reduction -/

namespace
  CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobsSatDecPolyManyOneRedMultiprocessorTaskOpenShopReleaseLateJobs

open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobs
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

private theorem reduction_examples :
    ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
      multiprocessorTaskOpenShopReleaseLateJobsDec
        (f (encodeCNF [[(0, true)], [(0, false), (1, true)]])) = true ∧
      multiprocessorTaskOpenShopReleaseLateJobsDec
        (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      multiprocessorTaskOpenShopReleaseLateJobsDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multiprocessorTaskOpenShopReleaseLateJobs
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, fun C hC => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    intro hsat
    obtain ⟨v, hv⟩ := hsat
    have ht := hv [(0, true)] (by simp)
    have hf := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
    obtain ⟨x, b, ⟨rfl, rfl⟩, ht⟩ := ht
    obtain ⟨x, b, ⟨rfl, rfl⟩, hf⟩ := hf
    exact Bool.noConfusion (ht.symm.trans hf)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MultiprocessorTaskOpenShopReleaseLateJobsSatDecPolyManyOneRedMultiprocessorTaskOpenShopReleaseLateJobs
