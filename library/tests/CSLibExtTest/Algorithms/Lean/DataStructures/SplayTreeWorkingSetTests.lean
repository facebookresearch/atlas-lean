/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.SplayTreeWorkingSet
import Mathlib.Tactic.IntervalCases

/-!
# Tests for `CSLibExt.Algorithms.Lean.DataStructures.SplayTreeWorkingSet`

* On the left path `4 → 3 → 2 → 1`, a search tree, the working-set theorem applies to the accesses
  `1, 2, 3, 4`, so its hypotheses are satisfiable.
* Repeated accesses to one key have working-set number `1` after the first, so their terms vanish.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.SplayTreeWorkingSetTests

open SplayTree

/-- The left path `4 → 3 → 2 → 1`. -/
private def path4 : BinaryTree ℕ :=
  .node 4 (.node 3 (.node 2 (.node 1 .nil .nil) .nil) .nil) .nil

private theorem ordered_path4 : BinarySearchTree.Ordered path4 := by
  simp [path4, BinarySearchTree.Ordered, BinarySearchTree.All]

private theorem mem_path4 (i : ℕ) (h1 : 1 ≤ i) (h4 : i ≤ 4) : i ∈ path4 := by
  interval_cases i <;> simp [path4, Membership.mem, BinarySearchTree.Mem]

-- The accesses `1, 2, 3, 4`: every access is a first access, with working-set numbers `1, 2, 3, 4`.
example : List.ofFn (workingSetNumber ((List.range 4).map fun j => j + 1)) = [1, 2, 3, 4] := by
  decide

example : (∑ j ∈ Finset.range 4, (cost (j + 1) (splayRun (fun j => j + 1) path4 j) : ℝ)) ≤
    9 * path4.numNodes * Real.logb 2 path4.numNodes + 5 * (4 : ℕ) +
      6 * ((List.ofFn (workingSetNumber ((List.range 4).map fun j => j + 1))).map
        fun k : ℕ => Real.logb 2 (k : ℝ)).sum :=
  working_set (fun j => j + 1) ordered_path4 4 fun j hj => mem_path4 (j + 1) (by omega) (by omega)

-- Accessing the key `1` three times: the working-set numbers are `1, 1, 1`.
example : List.ofFn (workingSetNumber ((List.range 3).map fun _ => 1)) = [1, 1, 1] := by
  decide

example : (∑ j ∈ Finset.range 3, (cost 1 (splayRun (fun _ => 1) path4 j) : ℝ)) ≤
    9 * path4.numNodes * Real.logb 2 path4.numNodes + 5 * (3 : ℕ) := by
  have h := working_set (fun _ => 1) ordered_path4 3 fun _ _ => mem_path4 1 le_rfl (by norm_num)
  have hws : List.ofFn (workingSetNumber ((List.range 3).map fun _ => 1)) = [1, 1, 1] := by
    decide
  rw [hws] at h
  simpa using h

end Cslib.Algorithms.Lean.SplayTreeWorkingSetTests
