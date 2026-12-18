/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.SplayTreeStaticFinger
import Mathlib.Tactic.IntervalCases

/-!
# Tests for `CSLibExt.Algorithms.Lean.DataStructures.SplayTreeStaticFinger`

* On the left path `4 → 3 → 2 → 1`, a search tree, the static finger theorem applies to the
  accesses `1, 2, 3, 4` with the finger `1`, so its hypotheses are satisfiable.
* With the finger at the accessed key, the distance terms vanish.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.SplayTreeStaticFingerTests

open SplayTree

/-- The left path `4 → 3 → 2 → 1`. -/
private def path4 : BinaryTree ℕ :=
  .node 4 (.node 3 (.node 2 (.node 1 .nil .nil) .nil) .nil) .nil

private theorem ordered_path4 : BinarySearchTree.Ordered path4 := by
  simp [path4, BinarySearchTree.Ordered, BinarySearchTree.All]

private theorem mem_path4 (i : ℕ) (h1 : 1 ≤ i) (h4 : i ≤ 4) : i ∈ path4 := by
  interval_cases i <;> simp [path4, Membership.mem, BinarySearchTree.Mem]

-- The accesses `1, 2, 3, 4` with the finger `1`.
example : (∑ j ∈ Finset.range 4, (cost (j + 1) (splayRun (fun j => j + 1) path4 j) : ℝ)) ≤
    (2 + Real.logb 2 3) * path4.numNodes * Real.logb 2 path4.numNodes +
      (4 * Real.logb 2 3 + 1) * (4 : ℕ) +
      6 * ∑ j ∈ Finset.range 4,
        Real.logb 2 ((fingerDist (BinarySearchTree.inorder path4).toFinset 1 (j + 1) : ℝ) + 1) :=
  static_finger (fun j => j + 1) ordered_path4 (mem_path4 1 le_rfl (by norm_num)) 4
    fun j hj => mem_path4 (j + 1) (by omega) (by omega)

-- Repeatedly accessing the finger: the distance terms are `log₂ 1 = 0`.
example (m : ℕ) : (∑ j ∈ Finset.range m, (cost 1 (splayRun (fun _ => 1) path4 j) : ℝ)) ≤
    (2 + Real.logb 2 3) * path4.numNodes * Real.logb 2 path4.numNodes +
      (4 * Real.logb 2 3 + 1) * m := by
  have h := static_finger (fun _ => 1) ordered_path4 (mem_path4 1 le_rfl (by norm_num)) m
    fun _ _ => mem_path4 1 le_rfl (by norm_num)
  simpa [fingerDist] using h

end Cslib.Algorithms.Lean.SplayTreeStaticFingerTests
