/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MatchingCutHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT to MATCHING CUT

The same polynomial-time map must send the empty conjunction to a yes-instance and both a
conjunction containing an empty clause and an input with a truncated unary header to no-instances.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MatchingCut

example : Cslib.Complexity.PolyManyOneRed satDec matchingCutDec :=
  satDec_polyManyOneRed_matchingCut

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    matchingCutDec (f (encodeCNF [])) = true ∧
    matchingCutDec (f (encodeCNF [[]])) = false ∧
    matchingCutDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_matchingCut
  refine ⟨f, hf, ?_⟩
  simp only [← h, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, ?_, satDec_of_decodeCNF_eq_none (by decide)⟩
  rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  rintro ⟨v, hv⟩
  obtain ⟨_, _, hm, _⟩ := hv [] (by simp)
  exact List.not_mem_nil hm
