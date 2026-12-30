/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.BentleyOttmannBalanced
import Mathlib.Tactic.NormNum

/-! # Tests for the streaming sweep -/

namespace Cslib.Algorithms.Lean.Geometry.BentleyOttmann

open AVL

-- No segments: no event, no output, and the only work is testing for termination.
example (S : Fin 0 → (ℝ × ℝ) × (ℝ × ℝ)) : StreamRun S [] 1 224 := by
  exact StreamRun.init (S := S) (StreamSteps.stop (S := S) .empty)

-- An extreme key with a right subtree: popping must leave that subtree intact.
example (i j : Fin 2) :
    let r := AvlTree.Tree.node 1 .empty (Event.finish (K := ℝ) j) .empty
    (pop (.node 2 .empty (.start i) r)).ret = some (.start i, r) := by
  rfl

-- On equality neither strict neighbor search may return the queried key.
example :
    let t := AvlTree.Tree.node 2 (.node 1 .empty 1 .empty) 3 (.node 1 .empty 5 .empty)
    (around 3 t).ret = (some 1, some 5) ∧ (around 4 t).ret = (some 3, some 5) := by
  exact ⟨rfl, rfl⟩

-- The second segment is given right endpoint first. They cross at (2, 2).
private def pair (i : Fin 2) : (ℝ × ℝ) × (ℝ × ℝ) :=
  if i = 0 then ((0, 0), (4, 4)) else ((3, 1), (1, 3))

example : (statusOrder pair 2 false).lt 0 1 ∧ (statusOrder pair 2 true).lt 1 0 := by
  constructor
  · change toLex (height pair 0 2, toLex (-slope pair 0, (0 : Fin 2))) <
      toLex (height pair 1 2, toLex (-slope pair 1, (1 : Fin 2)))
    norm_num [Prod.Lex.toLex_lt_toLex, height, slope, lineY, AnySegments.left, AnySegments.right,
      pair]
  · change toLex (height pair 1 2, toLex (slope pair 1, (1 : Fin 2))) <
      toLex (height pair 0 2, toLex (slope pair 0, (0 : Fin 2)))
    norm_num [Prod.Lex.toLex_lt_toLex, height, slope, lineY, AnySegments.left, AnySegments.right,
      pair]

-- A broken adjacency cancels its pending event by recomputing the crossing.
example : (reschedule pair (.node 1 .empty (.crossing (0, 1) (2, 2)) .empty) 1
    [(0, 1)] []).ret = .empty := by
  have h : schedule pair 1 (0, 1) = some (.crossing (0, 1) (2, 2)) := by
    norm_num [schedule, crossingPoint, height, slope, lineY, AnySegments.left, AnySegments.right,
      pair]
  simp [reschedule, batch, h, edit, AvlTree.delete, AvlTree.erase]

example (z : ℝ × ℝ) :
    reportOf (.start (0 : Fin 2)) = none ∧ reportOf (.finish (1 : Fin 2)) = none ∧
      reportOf (.crossing (0, (1 : Fin 2)) z) = some z := by
  exact ⟨rfl, rfl, rfl⟩

end Cslib.Algorithms.Lean.Geometry.BentleyOttmann
