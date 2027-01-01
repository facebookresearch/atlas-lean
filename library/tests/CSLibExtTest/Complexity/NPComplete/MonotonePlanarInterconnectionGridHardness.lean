/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MonotonePlanarInterconnectionGridHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to horizontally monotone grid interconnection
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MonotonePlanarInterconnectionGrid

/-- One reduction accepts an empty conjunction, rejects an empty clause, and
rejects a truncated SAT input. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    monotonePlanarInterconnectionGridDec (f (encodeCNF [])) = true ∧
    monotonePlanarInterconnectionGridDec (f (encodeCNF [[]])) = false ∧
    monotonePlanarInterconnectionGridDec (f [true, false, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_monotonePlanarInterconnectionGrid
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)
