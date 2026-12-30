/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.IncomingOutgoingLists

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.IncomingOutgoingListsTests

open IncomingOutgoingLists

private def lists : IncomingOutgoingLists 3 (fun i j => i ≠ 2 ∧ j = 2) where
  outgoing := ⟨[0, 1, 2], by decide, by decide, fun i => if i = 2 then [] else [2]⟩
  incoming := ⟨[0, 1, 2], by decide, by decide, fun j => if j = 2 then [1, 0] else []⟩
  outgoing_nodup := by decide
  incoming_nodup := by decide
  outgoing_edge := by unfold DirectedAdjacency.Edge; decide
  incoming_edge := by unfold DirectedAdjacency.Edge; decide

example : lists.incoming.adjacency 2 ≠ lists.outgoing.transpose.adjacency 2 := by decide

example : ([1, 0] : List (Fin 3)).Perm [0, 1] := lists.incoming_perm_transpose 2

example : lists.outgoing.adjacency 2 = [] := ((lists.empty_iff 2).1).mpr (by decide)

example : lists.incoming.adjacency 0 = [] := ((lists.empty_iff 0).2).mpr (by decide)

example : (lists.outgoing.adjacency 1).count 2 = 1 ∧ (lists.incoming.adjacency 2).count 1 = 1 :=
  lists.count_of_edge (by decide)

private def layout : lists.Layout 2 where
  vertex := ⟨fun i => BitVec.ofNat 2 i.val, by
    unfold Function.Injective
    decide⟩
  flags i := i == 1
  outgoingRef i := if i = 2 then 0 else 1
  incomingRef i := if i = 2 then 2 else 0
  contents p := if p = 2 then [1, 0] else if p = 1 then [2] else []
  outgoing_eq := by decide
  incoming_eq := by decide

example : layout.fetch true 2 = 2 := by decide

example : layout.contents (layout.fetch true 2) = [1, 0] := layout.fetch_contents true 2

example : layout.contents (layout.fetch false 1) = [2] := layout.fetch_contents false 1

example : layout.flags 1 = true := by decide

example : (([.read 1, .write 1 2, .compare 0 1, .fetch true 2, .readFlag 0,
    .writeFlag 1 false] : List (Access 3 2)).map Access.cost).sum = 6 := by decide

end Cslib.Algorithms.Lean.IncomingOutgoingListsTests
