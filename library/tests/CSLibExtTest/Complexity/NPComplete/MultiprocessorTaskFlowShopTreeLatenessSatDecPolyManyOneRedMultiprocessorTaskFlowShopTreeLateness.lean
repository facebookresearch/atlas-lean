/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLatenessSatDecPolyManyOneRedMultiprocessorTaskFlowShopTreeLateness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to the multiprocessor task flow shop

The same reduction accepts a satisfiable implication with a unit clause, rejects the result of
adding its negated consequent, and rejects an incomplete CNF encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLateness

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLateness

example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
      multiprocessorTaskFlowShopTreeLatenessDec
        (f (encodeCNF [[(0, false), (1, true)], [(0, true)]])) = true ∧
      multiprocessorTaskFlowShopTreeLatenessDec
        (f (encodeCNF [[(0, false), (1, true)], [(0, true)], [(1, false)]])) = false ∧
      multiprocessorTaskFlowShopTreeLatenessDec (f [true, true]) = false := by
  obtain ⟨f, hf, preserves⟩ :=
    satDec_polyManyOneRed_multiprocessorTaskFlowShopTreeLateness
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← preserves]
    exact (satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · rw [← preserves, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp h
    have h₀ : v 0 = true := by simpa using hv [(0, true)] (by simp)
    have h₁ : v 1 = false := by simpa using hv [(1, false)] (by simp)
    obtain ⟨i, b, hi, hb⟩ := hv [(0, false), (1, true)] (by simp)
    have hi' : (i, b) = (0, false) ∨ (i, b) = (1, true) := by simpa using hi
    rcases hi' with h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> simp_all
  · rw [← preserves]
    exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLateness
