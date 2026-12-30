/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CopelandManipulationTwoManipulatorsHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import Mathlib.Tactic.NormNum

/-! # Tests for the reduction to two-manipulator Copeland elections -/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.CopelandManipulationTwoManipulators

-- Below half, the same map accepts an empty conjunction and rejects an empty clause.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    copelandManipulationDec (1 / 3) (f (encodeCNF [])) = true ∧
    copelandManipulationDec (1 / 3) (f (encodeCNF [[]])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_copelandManipulation (1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨_, hv⟩
    simp at hv

-- Above half, an undecodable input is sent to a no-instance too.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    copelandManipulationDec (3 / 4) (f [true, false, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_copelandManipulation (3 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨f, hf, (h _).symm.trans (satDec_of_decodeCNF_eq_none (by decide))⟩
