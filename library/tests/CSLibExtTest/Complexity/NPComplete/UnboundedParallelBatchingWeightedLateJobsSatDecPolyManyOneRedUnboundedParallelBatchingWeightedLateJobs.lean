/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobsSatDecPolyManyOneRedUnboundedParallelBatchingWeightedLateJobs

/-! # Tests for the reduction from SAT to unbounded parallel-batching weighted late jobs -/

namespace CSLibExtTest.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobs

open Cslib.CookLevin
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobs

open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    unboundedParallelBatchingWeightedLateJobsDec (f (encodeCNF [[(1, true)], [(2, false)]])) =
      true ∧
    unboundedParallelBatchingWeightedLateJobsDec (f (encodeCNF [[(1, true)], [(1, false)]])) =
      false ∧
    unboundedParallelBatchingWeightedLateJobsDec (f []) = false := by
  obtain ⟨f, hpoly, hf⟩ := satDec_polyManyOneRed_unboundedParallelBatchingWeightedLateJobs
  refine ⟨f, hpoly, ?_, ?_, ?_⟩
  · rw [← hf, satDec_encodeCNF]
    refine ⟨fun n => decide (n = 1), ?_⟩
    intro C hC
    rcases List.mem_cons.mp hC with rfl | hC
    · exact ⟨1, true, by simp, rfl⟩
    · obtain rfl := List.mem_singleton.mp hC
      exact ⟨2, false, by simp, rfl⟩
  · rw [← hf, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨a, ha⟩
    have forced (b : Bool) (hb : [(1, b)] ∈ [[(1, true)], [(1, false)]]) : a 1 = b := by
      obtain ⟨x, c, hc, hv⟩ := ha _ hb
      simp only [List.mem_singleton, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact hv
    simpa [forced false (by simp)] using forced true (by simp)
  · rw [← hf]
    have h : ¬ ([] : List Bool) ∈ SATLang := by
      rintro ⟨φ, hφ, _⟩
      have := (decodeCNF_eq_some_iff [] φ).2 hφ.symm
      simp [decodeCNF, decodeCNFAux, readUnaryLength] at this
    simp [satDec, h]

end CSLibExtTest.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobs
