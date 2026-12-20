/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.AlignmentFilterTime
public meta import CSLibExt.Algorithms.Lean.Geometry.AlignmentFilterTime
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for counted alignment filtering
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry.AlignmentFilterTime.Tests

open MathlibExt.Algorithms.DominatedIntervalFilter

def three : AvlTree.Tree ℕ :=
  .node 2 (.node 1 .empty 1 .empty) 2 (.node 1 .empty 3 .empty)

example : (maxBelowT none three none).ret = some 3 := by decide
example : (maxBelowT (some 3) three none).ret = some 2 := by decide
example : (maxBelowT (some 1) three none).ret = none := by decide
example : (maxBelowT (some 2) three none).time = 4 := by decide

-- Exercise the full computation including CSLib's monadic merge sort.
#guard (filterT (Fin.elim0 : Fin 0 → Segment ℕ)).time == 0

-- Two event creations, one comparison, two dispatches, one insertion, a six-unit walk
-- (including the unsuccessful predecessor search) and a three-unit deletion.
#guard (filterT (fun _ : Fin 1 => (⟨-2, -2, 0, by decide⟩ : Segment ℕ))).time == 15

/-- The end of the first high score and the start of the next coincide at `1`. -/
def abutting : Fin 3 → Segment ℕ :=
  ![⟨0, 1, 1, by decide⟩, ⟨0, 0, 2, by decide⟩, ⟨1, 1, 2, by decide⟩]

-- No walk between the deletion and the insertion, or at the last coordinate.
#guard (filterT abutting).ret.2.map (fun s => decide (0 < s.walk.time)) ==
    [false, true, false, true, false, false]
#guard AvlTree.inorder (filterT abutting).ret.1 == [1, 2]

/-- The low score wins away from every input endpoint. -/
def interior : Fin 3 → Segment ℕ :=
  ![⟨1, 9, 1, by decide⟩, ⟨0, 3, 2, by decide⟩, ⟨7, 10, 2, by decide⟩]

#guard (AvlTree.inorder (filterT interior).ret.1).toFinset == (sweep interior).marked

-- Even when score and start coincide the keys distinguish the two copies.
#guard AvlTree.inorder (filterT (fun _ : Fin 2 =>
    (⟨0, 0, 3, by decide⟩ : Segment ℕ))).ret.1 == [0, 1]

/-- A later start with the same score must be considered before the old mark. -/
def tied : Fin 2 → Segment ℕ := ![⟨1, 2, 5, by decide⟩, ⟨0, 3, 5, by decide⟩]

#guard AvlTree.inorder (filterT tied).ret.1 == [0, 1]
-- At `3` only the old mark remains. The search, walk step and mark lookup cost five;
-- there is no further predecessor search.
#guard ((filterT tied).ret.2.map (fun s => s.walk.time))[2]? == some 5

end Cslib.Algorithms.Lean.Geometry.AlignmentFilterTime.Tests
