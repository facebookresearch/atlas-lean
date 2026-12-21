/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.TuringMachine.ThreeEqualBlocks
meta import MathlibExt.Computability.TuringMachine.ThreeEqualBlocks

open Turing TM0

private def report (w : List (Fin 3)) : ℕ × Bool :=
  let advance := fun c => (step threeBlockMachine c).getD c
  let c := advance^[(w.length + 2) * (2 * w.length + 6)] (init (w.map some))
  (c.q.val, (step threeBlockMachine c).isNone)

private def triple (k : ℕ) : List (Fin 3) :=
  List.replicate k 0 ++ List.replicate k 1 ++ List.replicate k 2

#guard report (triple 5) == (15, true)
-- Equal totals with a misplaced letter, and sorted input with a short middle block.
#guard report [0, 0, 1, 2, 1, 2] == (16, true)
#guard report (List.replicate 5 0 ++ List.replicate 4 1 ++ List.replicate 5 2) == (16, true)

private def words : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun w => [0 :: w, 1 :: w, 2 :: w]

#guard (List.range 7).all fun m => (words m).all fun w =>
  report w == (if w == triple (m / 3) then 15 else 16, true)
