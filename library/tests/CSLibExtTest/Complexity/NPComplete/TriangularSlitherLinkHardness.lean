/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TriangularSlitherLinkHardness
import CSLibExt.Complexity.NPComplete.TriangularSlitherLinkMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the reduction to TRIANGULAR SLITHER LINK -/

open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.TriangularSlitherLink

example : NPComplete triangularSlitherLinkDec :=
  ⟨triangularSlitherLink_mem_NP,
    NPHard.of_polyManyOneRed SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_triangularSlitherLink⟩

-- The same map accepts the empty formula but rejects an empty clause and a truncated code.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    triangularSlitherLinkDec (f (encodeCNF [])) = true ∧
    triangularSlitherLinkDec (f (encodeCNF [[]])) = false ∧
    triangularSlitherLinkDec (f [true, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_triangularSlitherLink
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨_, ha⟩
    have hnone := ha [] (by simp)
    simp at hnone
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl
