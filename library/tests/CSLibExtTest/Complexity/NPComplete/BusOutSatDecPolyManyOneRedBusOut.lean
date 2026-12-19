/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BusOutSatDecPolyManyOneRedBusOut
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Boundary inputs for the SAT-to-BUS-OUT reduction -/

open MetaMathlibExt.Complexity.NPComplete.BusOut
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- An empty conjunction, a conjunction with an empty clause, and a missing length prefix.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    busOutDec (f (encodeCNF [])) = true ∧ busOutDec (f (encodeCNF [[]])) = false ∧
    busOutDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_busOut
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨_, hs⟩
    simpa using hs [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl
