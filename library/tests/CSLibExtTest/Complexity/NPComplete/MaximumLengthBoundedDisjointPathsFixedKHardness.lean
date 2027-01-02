/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsFixedKHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to length-bounded disjoint paths with a fixed bound
-/

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsFixedK

-- The reduction transfers hardness, also at the smallest bound `K = 5`.
example : NPHard (fixedBoundDec 5) :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    (satDec_polyManyOneRed_maximumLengthBoundedDisjointPathsFixedK 5 le_rfl)

-- A single map separates satisfiable formulas, among them the empty one, from unsatisfiable
-- formulas and from bit strings that encode no formula.
example (K : ℕ) (hK : 5 ≤ K) : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    fixedBoundDec K (f (encodeCNF [])) = true ∧
    fixedBoundDec K (f (encodeCNF [[(0, true)], [(0, true), (1, false)]])) = true ∧
    fixedBoundDec K (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    fixedBoundDec K (f (encodeCNF [[]])) = false ∧ fixedBoundDec K (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_maximumLengthBoundedDisjointPathsFixedK K hK
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (DenseSAT.ToBinary.satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · exact (DenseSAT.ToBinary.satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · rw [Bool.eq_false_iff, Ne, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp_all
  · rw [Bool.eq_false_iff, Ne, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl
