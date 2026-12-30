/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespanHardness
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespanMultiprocessorTaskOpenShopPrecedenceMakespanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the SAT reduction to the MPT open shop with precedence and unit times -/

open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespan
open Cslib.Complexity Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary

/-- One polynomial-time map is correct on every CNF formula and on every undecodable input. -/
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∀ φ, multiprocessorTaskOpenShopPrecedenceMakespanDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
    ∀ x, decodeCNF x = none → multiprocessorTaskOpenShopPrecedenceMakespanDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multiprocessorTaskOpenShopPrecedenceMakespan
  refine ⟨f, hf, fun φ => ?_, fun x hx => ?_⟩
  · rw [← h, satDec_encodeCNF]
  · rw [← h, satDec_of_decodeCNF_eq_none hx]

/-- A one-literal formula goes to a yes-instance, and a formula with an empty clause to a
no-instance. -/
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    multiprocessorTaskOpenShopPrecedenceMakespanDec (f (encodeCNF [[(0, true)]])) = true ∧
    multiprocessorTaskOpenShopPrecedenceMakespanDec (f (encodeCNF [[]])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multiprocessorTaskOpenShopPrecedenceMakespan
  refine ⟨f, hf, ?_, Bool.eq_false_iff.2 fun hy => ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, satDec_encodeCNF] at hy
    obtain ⟨v, hv⟩ := hy
    simp at hv

/-- With membership in NP, the reduction makes the problem NP-complete. -/
example : NPComplete multiprocessorTaskOpenShopPrecedenceMakespanDec :=
  .mk multiprocessorTaskOpenShopPrecedenceMakespan_mem_NP
    (.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_multiprocessorTaskOpenShopPrecedenceMakespan)
