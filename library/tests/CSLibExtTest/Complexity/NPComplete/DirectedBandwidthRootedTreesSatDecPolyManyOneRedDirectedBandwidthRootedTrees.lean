/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DirectedBandwidthRootedTreesSatDecPolyManyOneRedDirectedBandwidthRootedTrees
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for directed bandwidth on binary rooted trees

The reduction transfers NP-hardness and separates consistent unit clauses from a
contradiction. The same map must reject the image of a truncated formula code.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace DirectedBandwidthRootedTreesSatDecPolyManyOneRedDirectedBandwidthRootedTrees

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.DirectedBandwidthRootedTrees

example : NPHard directedBandwidthRootedTreesDec :=
  NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_directedBandwidthRootedTrees

example : ∃ r : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime r ∧
    directedBandwidthRootedTreesDec (r (encodeCNF [[(1, true)], [(2, false)]])) = true ∧
    directedBandwidthRootedTreesDec (r (encodeCNF [[(1, true)], [(1, false)]])) = false ∧
    directedBandwidthRootedTreesDec (r [true, false, true]) = false := by
  obtain ⟨r, hr, spec⟩ := satDec_polyManyOneRed_directedBandwidthRootedTrees
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · rw [← spec, DenseSAT.ToBinary.satDec_encodeCNF]
    refine ⟨fun i => decide (i = 1), ?_⟩
    simp
  · rw [← spec, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    simp [CNFSat]
  · rw [← spec]
    exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)

end DirectedBandwidthRootedTreesSatDecPolyManyOneRedDirectedBandwidthRootedTrees
end CSLibExtTest.Complexity.NPComplete
