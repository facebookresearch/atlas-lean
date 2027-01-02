/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedKHardness
import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedKMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to short edge-disjoint paths with a fixed bound -/

open Cslib.Complexity Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedK

-- The reduction and the membership proof are about the same decision problem.
example (K : ℕ) (hK : 5 ≤ K) : NPComplete (fixedBoundDec K) :=
  NPComplete.mk (maximumLengthBoundedEdgeDisjointPathsFixedK_mem_NP K hK)
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      (satDec_polyManyOneRed_maximumLengthBoundedEdgeDisjointPathsFixedK K hK))

-- The least bound, where every line of the construction has one vertex, and a larger bound.
example : PolyManyOneRed satDec (fixedBoundDec 5) :=
  satDec_polyManyOneRed_maximumLengthBoundedEdgeDisjointPathsFixedK 5 le_rfl

example : PolyManyOneRed satDec (fixedBoundDec 12) :=
  satDec_polyManyOneRed_maximumLengthBoundedEdgeDisjointPathsFixedK 12 (by decide)

-- One map sends the empty formula and a formula with both signs of a variable to yes-instances,
-- and an empty clause, contradictory clauses and a string that encodes no formula to no-instances.
example (K : ℕ) (hK : 5 ≤ K) : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    fixedBoundDec K (f (encodeCNF [])) = true ∧
    fixedBoundDec K (f (encodeCNF [[(0, true), (1, false)], [(0, false)]])) = true ∧
    fixedBoundDec K (f (encodeCNF [[]])) = false ∧
    fixedBoundDec K (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    fixedBoundDec K (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_maximumLengthBoundedEdgeDisjointPathsFixedK K hK
  refine ⟨f, hf, ?_, ?_, ?_, ?_, (h _).symm.trans (satDec_of_decodeCNF_eq_none (by decide))⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h₁ := hv [(0, true)] (by simp)
    have h₂ := hv [(0, false)] (by simp)
    simp_all
