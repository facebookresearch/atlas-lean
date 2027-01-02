/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BordaManipulationTwoManipulatorsSatDecPolyManyOneRedBordaManipulation
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # One reduction for a satisfiable CNF, an empty clause, and malformed input -/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.BordaManipulationTwoManipulators

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    bordaManipulationDec (f (encodeCNF [])) = true ∧
    bordaManipulationDec (f (encodeCNF [[]])) = false ∧
    bordaManipulationDec (f [true, false, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_bordaManipulation
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)
