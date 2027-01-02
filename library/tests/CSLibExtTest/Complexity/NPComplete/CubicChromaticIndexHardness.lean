/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicChromaticIndexHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT to CHROMATIC INDEX of cubic graphs

One polynomial-time map must send the empty conjunction to a cubic graph with an edge 3-coloring,
and both a conjunction with an empty clause and a truncated input to no-instances.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.CubicChromaticIndex

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    cubicChromaticIndexDec (f (encodeCNF [])) = true ∧
    cubicChromaticIndexDec (f (encodeCNF [[]])) = false ∧
    cubicChromaticIndexDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_cubicChromaticIndex
  refine ⟨f, hf, ?_⟩
  simp only [← h, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, ?_, satDec_of_decodeCNF_eq_none (by decide)⟩
  rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  rintro ⟨v, hv⟩
  obtain ⟨_, _, hm, _⟩ := hv [] (by simp)
  exact List.not_mem_nil hm
