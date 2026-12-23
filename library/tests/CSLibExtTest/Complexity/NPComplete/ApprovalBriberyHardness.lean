/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.ApprovalBriberyHardness

/-!
# Tests for the reduction from SAT to APPROVAL BRIBERY

The reduction from VERTEX COVER sends the graph with one edge and cover size one to the election
whose candidates are the edge and the distinguished candidate, with two vertex voters, one dummy
voter and one pad voter, and it sends a string that is not a graph encoding to a rejected instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ApprovalBribery

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open Cslib.Complexity.Karp (encodeKG)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec approvalBriberyDec :=
  satDec_polyManyOneRed_approvalBribery

/-- The graph on two vertices with the edge `{0, 1}` and cover size one becomes the election in
which both vertex voters and the pad voter approve the edge and the dummy voter approves `p`. -/
example : instOf (encodeKG 1 2 [true]) =
    (2, [[true, false], [true, false], [false, true], [true, false]], 1, 1) := by
  decide

/-- Bribing the voter of vertex `0` to approve `p` alone ties `p` with the edge. -/
example : approvalBriberyDec (reduce (encodeKG 1 2 [true])) = true := by
  have he : instOf (encodeKG 1 2 [true]) =
      (2, [[true, false], [true, false], [false, true], [true, false]], 1, 1) := by decide
  have hw : WellFormed ((2, [[true, false], [true, false], [false, true], [true, false]], 1, 1) :
      ApprovalBriberyInstance) := by
    unfold WellFormed
    decide
  have hf : ApprovalBriberyFeasible
      ((2, [[true, false], [true, false], [false, true], [true, false]], 1, 1) :
        ApprovalBriberyInstance) :=
    ⟨[[false, true], [true, false], [false, true], [true, false]], rfl, by decide, by decide,
      by unfold IsApprovalWinner; decide⟩
  simp [reduce, he, approvalBriberyDec, bitDecode_bitEncode, hw, hf]

/-- A string with a single zero is not a graph encoding and goes to a rejected instance. -/
example : approvalBriberyDec (reduce [false]) = false := by
  have he : instOf [false] = noInstance := by decide
  simp [reduce, he, approvalBriberyDec_noInstance]

end MetaMathlibExt.Complexity.NPComplete.ApprovalBribery
