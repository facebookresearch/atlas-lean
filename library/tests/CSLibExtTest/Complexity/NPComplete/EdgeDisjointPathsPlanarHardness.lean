/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EdgeDisjointPathsPlanarHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to planar edge-disjoint paths

The same map produces a well-formed routable instance on a satisfiable formula and rejects
both an empty clause and a truncated bit string.
-/

namespace CSLibExtTest.Complexity.NPComplete.EdgeDisjointPathsPlanarHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.EdgeDisjointPathsPlanar
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∃ g, bitDecode (f (encodeCNF [[(0, true)], [(1, false), (0, true)]])) = some g ∧
      WellFormed g ∧ EdgeDisjointPathsPlanarFeasible g) ∧
    edgeDisjointPathsPlanarDec (f (encodeCNF [[]])) = false ∧
    edgeDisjointPathsPlanarDec (f [true, false, true]) = false := by
  classical
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_edgeDisjointPathsPlanar
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · have h : edgeDisjointPathsPlanarDec
        (f (encodeCNF [[(0, true)], [(1, false), (0, true)]])) = true := by
      rw [← he, satDec_encodeCNF]
      exact ⟨fun _ => true, by simp⟩
    unfold edgeDisjointPathsPlanarDec at h
    split at h
    · exact ⟨_, by assumption, of_decide_eq_true h⟩
    · contradiction
  · rw [← he, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.EdgeDisjointPathsPlanarHardness
