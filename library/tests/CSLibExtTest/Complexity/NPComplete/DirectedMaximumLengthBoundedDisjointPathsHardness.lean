/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPathsHardness
import CSLibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPathsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to DIRECTED MAXIMUM LENGTH-BOUNDED DISJOINT PATHS

Membership in NP and the reduction are about the same language, so they give NP-completeness.
One polynomial-time map sends satisfiable formulas, the empty one included, to yes-instances, and
two contradictory unit clauses, an empty clause and a truncated bit string to no-instances.
-/

namespace CSLibExtTest.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPathsHardness

open Cslib.Complexity Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPaths

example : NPComplete directedMaximumLengthBoundedDisjointPathsDec :=
  .mk directedMaximumLengthBoundedDisjointPaths_mem_NP
    (.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_directedMaximumLengthBoundedDisjointPaths)

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    directedMaximumLengthBoundedDisjointPathsDec (f (encodeCNF [])) = true ∧
    directedMaximumLengthBoundedDisjointPathsDec
      (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    directedMaximumLengthBoundedDisjointPathsDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    directedMaximumLengthBoundedDisjointPathsDec (f (encodeCNF [[]])) = false ∧
    directedMaximumLengthBoundedDisjointPathsDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_directedMaximumLengthBoundedDisjointPaths
  refine ⟨f, hf, ?_⟩
  simp only [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  refine ⟨⟨fun _ => true, by simp⟩, ⟨fun _ => true, by simp⟩, ?_, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    cases e : v 0 <;> simp [e] at hv
  · rintro ⟨v, hv⟩
    simp at hv
  · simp [satDec_of_decodeCNF_eq_none (show decodeCNF [true] = none by decide)]

end CSLibExtTest.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPathsHardness
