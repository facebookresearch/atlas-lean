/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.GreedyDisjunctTests
meta import MathlibExt.Combinatorics.Coding.GreedyDisjunctTests

open GroupTesting.GreedyDisjunct MathlibExt.Combinatorics.Coding.DisjunctColumns

-- Concrete kernel-checked application at N>d with more columns than symbols. This uses
-- 8 symbols, 40 greedy coordinates, 320 binary tests; all coalitions of size ≤2 are covered.
example : IsDisjunct (fun i ↦ Finset.univ.filter fun r ↦ test 9 8 40 r i = true) 2 ∧
    (binaryRows 9 8 40).length = 320 :=
  ⟨(disjunct_tests 2 9).1, (binaryRows_spec 2 9).1⟩

-- Greedy score updates distinguish columns that collided in a previous coordinate. Check the
-- actual stored table, including the first-symbol tie break and reverse coordinate order.
/-- info: [[0, 1, 0, 1, 1], [0, 1, 1, 0, 0], [0, 1, 0, 1, 0]] -/
#guard_msgs in
#eval (table 5 2 3).map (fun v ↦ v.toList.map Fin.val)

-- This smaller parameter choice already suffices; exhaustive checking is test-only.
/-- info: true -/
#guard_msgs in
#eval decide (∀ i j k : Fin 6, i ≠ j → i ≠ k → ∃ r : Fin 3 × Fin 4,
  test 6 4 3 r i = true ∧ test 6 4 3 r j = false ∧ test 6 4 3 r k = false)

-- Three coordinates × two symbols × (0+1+2+3+4) earlier-column entries.
/-- info: 60 -/
#guard_msgs in
#eval (run 5 2 3).2
