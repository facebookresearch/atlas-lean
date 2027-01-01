/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Computability.Complexity.ModularTotalSearch.LonelyMod

/-! Tests for the equality of the class of LONELY_q and `PPA_q`, and for the maps of the two
reductions on small instances. -/

open Cslib.SearchProblemsWanted

namespace Cslib.Complexity.ModularTotalSearch.LonelyModTests

/-! ### The class -/

-- The least modulus that the theorem covers.
example : syntacticClass (lonelyMod 2) = PPAMod 2 := syntacticClass_lonelyMod 2 le_rfl

-- A total search problem reduces to LONELY_3 exactly when it reduces to BIPARTITE_3.
example {R : SearchRel} (hR : R ∈ TFNP) :
    SearchRed R (lonelyMod 3) ↔ SearchRed R (bipartiteMod 3) := by
  have h := Set.ext_iff.1 (syntacticClass_lonelyMod 3 (by decide)) R
  simpa only [PPAMod, syntacticClass, Set.mem_ofPred_eq, hR, true_and] using h

/-! ### Reading a LONELY_q instance -/

-- Valid: one designated vertex of `[2]¹`, listed once or twice.
example : validB 2 ([false], [(2, 0, 0)], [[false]]) = true := by decide
example : validB 2 ([false], [(2, 0, 0)], [[false], [false]]) = true := by decide

-- Not valid: no designated vertex, two of them, a bitstring of the wrong length, or dimension `0`.
example : validB 2 ([false], [(2, 0, 0)], []) = false := by decide
example : validB 2 ([false], [(2, 0, 0)], [[false], [true]]) = false := by decide
example : validB 2 ([false], [(2, 0, 0)], [[false, true]]) = false := by decide
example : validB 2 ([], [(2, 0, 0)], [[]]) = false := by decide

-- Not valid: the two bits `11` write no digit below `3`.
example : validB 3 ([false], [], [[true, true]]) = false := by decide

-- The circuit `¬x₀` makes `{0, 1}` a hyperedge of `[2]¹`; the circuit `x₀` makes none.
example : covB 2 1 [(2, 0, 0)] [false] = true := by decide
example : covB 2 1 [(3, 0, 0)] [false] = false := by decide

/-! ### The graph of a LONELY_q instance -/

-- The covered and designated vertex `0`: the designated node, its hyperedge and its group.
example : ls 2 ([false], [(2, 0, 0)], [[false]]) (nd 2 0 [false]) =
    [nd 2 1 [false], nd 2 2 [false], nd 2 3 [false]] := by decide

-- The uncovered vertex `1`, not designated: its group only, so its degree `1` is odd.
example : ls 2 ([false], [(3, 0, 0)], [[false]]) (nd 2 0 [true]) = [nd 2 3 [false]] := by decide

-- The designated node lists the designated vertices, and the hyperedge its two vertices.
example : ls 2 ([false], [(2, 0, 0)], [[false]]) (nd 2 1 [false]) = [nd 2 0 [false]] := by decide
example : ls 2 ([false], [(2, 0, 0)], [[false]]) (nd 2 2 [false]) =
    [nd 2 0 [false], nd 2 0 [true]] := by decide

-- A hyperedge has one node, that of its least vertex, and a bitstring with two tags is isolated.
example : ls 2 ([false], [(2, 0, 0)], [[false]]) (nd 2 2 [true]) = [] := by decide
example : ls 2 ([false], [(2, 0, 0)], [[false]]) [true, true, true, false, false, false] = [] := by
  decide

/-! ### The slots of a BIPARTITE_q instance -/

-- With the gates `¬x₀, x₁`, each node has one neighbour, the node with its first bit flipped.
example : nbs 1 [(2, 0, 0), (3, 1, 0)] [false, true] = [[true, true]] := by decide

-- A number of listed nodes past the end of the gate values changes nothing.
example : nbs 7 [(2, 0, 0), (3, 1, 0)] [false, true] = [[true, true]] := by decide

-- Nodes on one side are not adjacent, even when each lists the other.
example : nbs 1 [(3, 0, 0), (2, 1, 0)] [false, true] = [] := by decide

-- For `q = 2`, the slot of the edge at `00` remains, and the other slot of its block is matched
-- with the slot of the same edge at `10`.
example : nextT 2 1 [(2, 0, 0), (3, 1, 0)] (0, [false, false], 0) = (0, [false, false], 0) := by
  decide
example : nextT 2 1 [(2, 0, 0), (3, 1, 0)] (1, [false, false], 0) = (0, [true, false], 0) := by
  decide
example : nextT 2 1 [(2, 0, 0), (3, 1, 0)] (0, [true, false], 0) = (1, [false, false], 0) := by
  decide

-- At `10` it is the slot without an edge that remains.
example : nextT 2 1 [(2, 0, 0), (3, 1, 0)] (1, [true, false], 0) = (1, [true, false], 0) := by
  decide

-- A block without edges is a cycle.
example : nextT 3 1 [(2, 0, 0), (3, 1, 0)] (2, [false, false], 1) = (0, [false, false], 1) := by
  decide

-- A slot is read back from its vertex.
example : dec 3 [(2, 0, 0), (3, 1, 0)] [false, false]
    (code 3 [(2, 0, 0), (3, 1, 0)] (2, [false, true], 1)) = (2, [false, true], 1) := by decide

-- The designated vertices for `q = 3` and the node `10` of degree `1`: two slots without an edge.
example : (des 3 ([true, false], 1, [(2, 0, 0), (3, 1, 0)])).length = 2 := by decide

end Cslib.Complexity.ModularTotalSearch.LonelyModTests
