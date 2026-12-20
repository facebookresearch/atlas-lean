/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespanHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the SAT reduction to unit-time dedicated-processor scheduling -/

open MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespan
open Cslib.Complexity Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary

-- The same polynomial-time map handles formulas of either truth status and malformed inputs.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∀ φ, unitDedicatedProcessorMakespanDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
    (∀ x, decodeCNF x = none → unitDedicatedProcessorMakespanDec (f x) = false) := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_unitDedicatedProcessorMakespan
  refine ⟨f, hf, fun φ => ?_, fun x hx => ?_⟩
  · rw [← h, satDec_encodeCNF]
  · rw [← h, satDec_of_decodeCNF_eq_none hx]

-- Hardness follows without any NP-membership assumption on scheduling.
example : NPHard unitDedicatedProcessorMakespanDec :=
  NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_unitDedicatedProcessorMakespan
