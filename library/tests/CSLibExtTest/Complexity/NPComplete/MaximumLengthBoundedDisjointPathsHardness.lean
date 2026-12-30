/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to MAXIMUM LENGTH-BOUNDED DISJOINT PATHS -/

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPaths

example : NPHard maximumLengthBoundedDisjointPathsDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_maximumLengthBoundedDisjointPaths

-- One polynomial-time map sends the empty formula and a satisfiable clause to yes-instances, and an
-- empty clause, two contradictory clauses and a bit string that encodes no formula to no-instances.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    maximumLengthBoundedDisjointPathsDec (f (encodeCNF [])) = true ∧
    maximumLengthBoundedDisjointPathsDec (f (encodeCNF [[(0, true), (1, false)]])) = true ∧
    maximumLengthBoundedDisjointPathsDec (f (encodeCNF [[]])) = false ∧
    maximumLengthBoundedDisjointPathsDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    maximumLengthBoundedDisjointPathsDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_maximumLengthBoundedDisjointPaths
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h1 := hv [(0, true)] (by simp)
    have h2 := hv [(0, false)] (by simp)
    simp_all
  · rw [← h]
    exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)
