/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFourHardness
import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFourMaximumLengthBoundedEdgeDisjointPathsFourMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # NP-completeness and boundary cases for the four-hop reduction -/

namespace CSLibExtTest.MaximumLengthBoundedEdgeDisjointPathsFour

open MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedK
open MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFour
open Cslib.Complexity
open Cslib.CookLevin (encodeCNF)

example : NPComplete (fixedBoundDec 4) :=
  NPComplete.mk maximumLengthBoundedEdgeDisjointPathsFour_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_maximumLengthBoundedEdgeDisjointPathsFour)

-- The empty conjunction needs only the padding path.
example : fixedBoundDec 4 (reduce (encodeCNF [])) = true := by
  rw [← satDec_eq, DenseSAT.ToBinary.satDec_encodeCNF]
  exact ⟨fun _ => false, by simp⟩

-- An empty clause cannot supply its own path.
example : fixedBoundDec 4 (reduce (encodeCNF [[]])) = false := by
  rw [← satDec_eq, ← Bool.not_eq_true, DenseSAT.ToBinary.satDec_encodeCNF]
  simp [Cslib.Logic.LegacyPL.CNFSat]

-- No length prefix: the reduction emits the fixed malformed instance.
example : fixedBoundDec 4 (reduce []) = false := by
  have he : reduce [] = MetaMathlibExt.BitstringEncoding.bitEncode noInstance := rfl
  rw [he]
  simp [fixedBoundDec, noInstance, withBound,
    MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPaths.WellFormed]

end CSLibExtTest.MaximumLengthBoundedEdgeDisjointPathsFour
