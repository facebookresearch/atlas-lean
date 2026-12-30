/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CaterpillarArboricityTwo.Hardness
import CSLibExt.Complexity.NPComplete.CaterpillarArboricityTwo.Membership
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests of the reduction to caterpillar arboricity at most two -/

open MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo
open Cslib.Complexity Cslib.CookLevin

-- A missing length field and the code of a formula with zero clauses must be distinguished.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    caterpillarArboricityTwoDec (f []) = false ∧ caterpillarArboricityTwoDec (f [false]) = true := by
  obtain ⟨f, hp, h⟩ := satDec_polyManyOneRed_caterpillarArboricityTwo
  refine ⟨f, hp, ?_, ?_⟩
  · rw [← h]
    exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl
  · rw [← h]
    exact (DenseSAT.ToBinary.satDec_encodeCNF []).mpr ⟨fun _ => false, by simp⟩

-- The two independent directions combine for the same canonical bit-string language.
example : NPComplete caterpillarArboricityTwoDec :=
  NPComplete.mk caterpillarArboricityTwo_mem_NP
    (NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_caterpillarArboricityTwo)
