/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RegisterSufficiencyForLoopsHardness
import CSLibExt.Complexity.NPComplete.RegisterSufficiencyForLoopsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to register sufficiency for loops
-/

namespace CSLibExtTest.Complexity.NPComplete.RegisterSufficiencyForLoopsHardness

open MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyForLoops
open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary

-- The hardness and membership results concern exactly the same bit-string language.
private theorem complete : Cslib.Complexity.NPComplete registerSufficiencyForLoopsDec :=
  Cslib.Complexity.NPComplete.mk registerSufficiencyForLoops_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_registerSufficiencyForLoops)

-- A single map handles both an empty formula and a malformed input, not just parsed CNFs.
private theorem boundaries : ∃ f : List Bool → List Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    registerSufficiencyForLoopsDec (f (encodeCNF [])) = true ∧
    registerSufficiencyForLoopsDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_registerSufficiencyForLoops
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.RegisterSufficiencyForLoopsHardness
