/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConsistentFiniteAutomatonBinary
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # The reduction separates the empty formula, an empty clause and a missing header -/

open MetaMathlibExt.Complexity.NPComplete.ConsistentFiniteAutomatonBinary
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    consistentFiniteAutomatonBinaryDec (f (encodeCNF [])) = true ∧
    consistentFiniteAutomatonBinaryDec (f (encodeCNF [[]])) = false ∧
    consistentFiniteAutomatonBinaryDec (f []) = false := by
  obtain ⟨f, hp, h⟩ := satDec_polyManyOneRed_consistentFiniteAutomatonBinary
  refine ⟨f, hp, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  rintro ⟨a, ha⟩
  obtain ⟨_, _, hm, _⟩ := ha [] (by simp)
  exact List.not_mem_nil hm
