/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Combinatorics.ClauseCoverMasks

open Combinatorics.ClauseCovers Finset

-- These masks prescribe different arcs even though their unique successor permutation is equal.
#guard completions (false, false, false) = completions (false, true, false)
#guard (completions (false, false, false)).card = 1
#guard ∀ p ∈ completions (false, false, false), List.ofFn p = [3, 2, 1, 0]
#guard ∀ p ∈ completions (true, false, true), List.ofFn p = [1, 3, 0, 2]
#guard (completions (true, true, true)).card = 0
-- Singleton masks on the first and third marked arcs, checked separately.
#guard ∀ p ∈ completions (true, false, false), List.ofFn p = [1, 2, 3, 0]
#guard ∀ p ∈ completions (false, false, true), List.ofFn p = [3, 2, 0, 1]
#guard (∑ m : Bool × Bool × Bool, (completions m).card) = 7
#guard adjacency (2 : ℕ) 3 5 1 2 = 4
#guard adjacency (2 : ℕ) 3 5 2 1 = 1
#guard adjacency (2 : ℕ) 3 5 0 1 = 2
#guard adjacency (2 : ℕ) 3 5 2 0 = 5
#guard (adjacency (2 : ℕ) 3 5).permanent = 42
#guard (adjacency (0 : ℕ) 0 0).permanent = 1

example : (adjacency (2 : ℕ) 3 5).permanent = 42 := by rw [weighted_permanent]; norm_num

example (r : ℤ) : (adjacency r 0 0).permanent = 1 + r := by simp [weighted_permanent]

-- Couple two disjoint components by forcing the second mask to complement the first.
private def allowed := (univ : Finset (Bool → Bool × Bool × Bool)).filter fun m ↦
  m true = (!(m false).1, !(m false).2.1, !(m false).2.2)

#guard allowed.card = 8
#guard (∑ m ∈ allowed, (Fintype.piFinset (fun j ↦ completions (m j))).card) = 6

example : (∑ m ∈ allowed, (Fintype.piFinset (fun j ↦ completions (m j))).card) =
    (allowed.filter (fun m ↦ ∀ j, m j ≠ (true, true, true))).card := family_count allowed
