/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.CTL.FairLinear
meta import CSLibExt.Logics.CTL.FairLinear

/-! # Tests for the counted fair CTL checker -/

namespace Cslib.CTL.Fair.Linear.Tests

open Algorithms.Lean

-- From 0 one can enter a two-cycle or deadlock at 3. The loop at 4 is unreachable from 0.
private def graph : DirectedAdjacency (Fin 5) where
  vertices := List.finRange 5
  vertices_nodup := List.nodup_finRange 5
  vertices_complete := List.mem_finRange
  adjacency
    | 0 => [1, 3, 1]
    | 1 => [2]
    | 2 => [1]
    | 3 => []
    | _ => [4]

private def answers {k : ℕ} (F : Fin k → Fin 5 → Bool) (φ : Formula (Fin 5)) : List Bool :=
  let out := checkC graph F (· == ·) φ
  graph.vertices.map out.1

private def noSets : Fin 0 → Fin 5 → Bool := Fin.elim0

-- Repeated edges cost work but do not introduce duplicates in a reverse row.
#guard graph.adjacencyEntryCount == 6
#guard (reverseC graph).1.adjacency 1 == [0, 2]
#guard (reverseC graph).1.adjacencyEntryCount == 5
-- One root, four discoveries and five entries give ten transitions. DFS also stores
-- two four-element orders and three parent pairs. The loop at 4 is not scanned.
#guard (passC graph [0]).2 == 4 + 2 + 4 * 10 + 2 * (4 + 4 + 3)

-- Empty family, one empty set, repeated sets, and two different obligations on one cycle.
#guard answers noSets (.existsGlobally .top) == [true, true, true, false, true]
#guard answers (fun (_ : Fin 1) _ => false) (.existsGlobally .top) == List.replicate 5 false
#guard answers (fun (_ : Fin 2) v => v == 4) (.existsGlobally .top) ==
  [false, false, false, false, true]
#guard answers (fun (i : Fin 2) v => v.val == i.val + 1) (.existsGlobally .top) ==
  [true, true, true, false, false]

-- Removing 1 breaks the cycle. A deadlock cannot supply the fair suffix for next or until.
#guard answers noSets (.existsGlobally (.not (.atom 1))) == [false, false, false, false, true]
#guard answers noSets (.existsNext (.atom 3)) == List.replicate 5 false
#guard answers noSets (.existsUntil .top (.atom 3)) == List.replicate 5 false
#guard answers noSets (.existsUntil (.atom 1) (.atom 2)) == [false, true, true, false, false]

-- The two failure modes of universal until occur at 0 and 4. At 3 it holds vacuously.
#guard answers noSets (.forallUntil (.atom 1) (.atom 2)) == [false, true, true, true, false]
#guard answers noSets (.forallUntil .top (.atom 2)) == [true, true, true, true, false]
#guard answers noSets (.and (.atom 0) (.existsNext (.atom 1))) ==
  [true, false, false, false, false]

example (φ : Formula (Fin 5)) :
    (checkC graph noSets (· == ·) φ).2 ≤ 1024 * (1 + graph.vertices.length +
      graph.adjacencyEntryCount) * nodes φ := by
  simpa using (fairModelChecking_linear graph noSets (· == ·) φ).2.2

-- Reading the cost of EU forces its seed scan. The nested Boolean tables must not
-- recompute the valuation at each lookup. The fold visits the two vertices right to left.
private def loops : DirectedAdjacency (Fin 2) where
  vertices := List.finRange 2
  vertices_nodup := List.nodup_finRange 2
  vertices_complete := List.mem_finRange
  adjacency v := [v]

private def observed (v : Fin 2) (_ : Unit) : Bool :=
  dbg_trace "read {v}"
  v == 0

/--
info: read 1
read 0
---
info: 859
-/
#guard_msgs in
#eval (checkC loops (Fin.elim0 : Fin 0 → Fin 2 → Bool) observed
  (.existsUntil .top (Nat.repeat Formula.not 16 (.atom ())))).2

end Cslib.CTL.Fair.Linear.Tests
