/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.Rope

/-!
# Tests for ropes

Examples of the represented sequence, the cached values, concatenation and well-formedness:
a balanced rope with chunk bound two, a rope with a wrong cache, an empty chunk, an oversized
chunk, an unbalanced concatenation of well-formed ropes, and the chunk bound zero.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RopeTests

open Cslib.Algorithms.Lean

/-- A rope for the sequence `1, 2, 3, 4, 5` with leaves of at most two elements. -/
def sample : Rope Nat :=
  .node 5 2 (.node 4 1 (.leaf [1, 2]) (.leaf [3, 4])) (.leaf [5])

example : sample.toList = [1, 2, 3, 4, 5] := rfl
example : sample.cachedLength = 5 := rfl
example : sample.cachedHeight = 2 := rfl
example : sample.height = 2 := rfl

example : sample.WellFormed 2 := by
  simp [sample, Rope.WellFormed, Rope.toList, Rope.height]

/-- The same rope is not well formed for the chunk bound one. -/
example : ¬ sample.WellFormed 1 := by
  simp [sample, Rope.WellFormed]

/-- A wrong cached length breaks well-formedness. -/
example : ¬ (Rope.node 4 1 (.leaf [1, 2]) (.leaf [3, 4, 5]) : Rope Nat).WellFormed 3 := by
  simp [Rope.WellFormed, Rope.toList]

/-- A wrong cached height breaks well-formedness. -/
example : ¬ (Rope.node 2 2 (.leaf [1]) (.leaf [2]) : Rope Nat).WellFormed 1 := by
  simp [Rope.WellFormed, Rope.toList, Rope.height]

/-- An empty chunk breaks well-formedness. -/
example : ¬ (Rope.leaf [] : Rope Nat).WellFormed 3 := by
  simp [Rope.WellFormed]

/-- No rope tree is well formed for the chunk bound zero. -/
example (t : Rope Nat) : ¬ t.WellFormed 0 := by
  induction t with
  | leaf chunk =>
      simp only [Rope.WellFormed, Nat.le_zero, List.length_eq_zero_iff]
      exact fun h => h.1 h.2
  | node n h l r ihl _ => exact fun hw => ihl hw.1

/-- Concatenation creates one node from the cached values at the roots. -/
example : Rope.concat sample (.leaf [6]) = .node 6 3 sample (.leaf [6]) := rfl

example : (Rope.concat sample (.leaf [6])).toList = [1, 2, 3, 4, 5, 6] := rfl

/-- Concatenation does not rebalance: a well-formed rope of height two and a leaf give a node
whose children's heights differ by two. -/
example : ¬ (Rope.concat sample (.leaf [6])).WellFormed 2 := by
  simp [sample, Rope.concat, Rope.WellFormed, Rope.toList, Rope.height, Rope.cachedLength,
    Rope.cachedHeight]

/-- Concatenating two leaves gives a well-formed rope. -/
example : (Rope.concat (.leaf [1, 2]) (.leaf [3]) : Rope Nat).WellFormed 2 := by
  simp [Rope.concat, Rope.WellFormed, Rope.toList, Rope.height, Rope.cachedLength,
    Rope.cachedHeight]

end Cslib.Algorithms.Lean.RopeTests
