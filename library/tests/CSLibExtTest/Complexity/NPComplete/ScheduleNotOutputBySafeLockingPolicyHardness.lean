/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ScheduleNotOutputBySafeLockingPolicyHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SAT reduces to SCHEDULE NOT OUTPUT BY ANY SAFE LOCKING POLICY: tests

The reduction sends a graph to a schedule that no safe locking policy produces exactly when the
graph has a proper coloring with three colors.
-/

namespace CSLibExtTest.Complexity.NPComplete.ScheduleNotOutputBySafeLockingPolicyHardness

open MetaMathlibExt.Complexity.NPComplete.ScheduleNotOutputBySafeLockingPolicy
open MetaMathlibExt.BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp

-- With one edge `(0, 1)`, vertex `0` having color `0` or `1` rules out the first reading
-- transaction of layer `0` or `1`, and vertex `1` having color `0` rules out the other two of
-- layer `0`.
example : kill [(0, 1)] 13 = [1] ∧ kill [(0, 1)] 14 = [5] ∧ kill [(0, 1)] 17 = [2, 3] := by
  decide +kernel

-- Without edges and padding there is one layer: transaction `0` writes entities `0` and `4`
-- around three transactions that read both.
example : out ([], (0, [], 3)) = (4, [(0, 0, true),
    (1, 0, false), (1, 4, false), (1, 1, true), (2, 0, false), (2, 4, false), (2, 2, true),
    (3, 0, false), (3, 4, false), (3, 3, true), (0, 4, true)]) := by
  decide +kernel

-- No safe policy produces the schedule of a single edge, since the edge can be colored.
example : scheduleNotOutputBySafeLockingPolicyDec
    (bitEncode (out ([true], (2, [(0, 1)], 3)))) = true := by
  rw [dec_out (by decide)]
  refine ⟨fun v => Fin.ofNat 3 v, fun e he => ?_⟩
  obtain rfl : e = (0, 1) := by simpa using he
  decide

-- A safe policy produces the schedule of the complete graph on four vertices.
example : scheduleNotOutputBySafeLockingPolicyDec (bitEncode (out ([true],
    (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 3)))) = false := by
  rw [← Bool.not_eq_true, dec_out (by decide)]
  rintro ⟨c, hc⟩
  have h : ∀ x y z w : Fin 3, ¬(x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) := by decide
  exact h (c 0) (c 1) (c 2) (c 3) ⟨hc (0, 1) (by simp), hc (0, 2) (by simp), hc (0, 3) (by simp),
    hc (1, 2) (by simp), hc (1, 3) (by simp), hc (2, 3) (by simp)⟩

-- The problem is NP-hard.
example : NPHard scheduleNotOutputBySafeLockingPolicyDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_scheduleNotOutputBySafeLockingPolicy

end CSLibExtTest.Complexity.NPComplete.ScheduleNotOutputBySafeLockingPolicyHardness
