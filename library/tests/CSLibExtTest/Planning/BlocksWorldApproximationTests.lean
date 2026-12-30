/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.BlocksWorldApproximation

/-!
# Tests for misplaced blocks and unstack-then-build plans in the blocks world

The examples check that no block is misplaced when the goal is the initial state, for every state;
give, from the tower of $3$ blocks to the reversed tower, the least number of moves $3$, the two
counts $2$ and $2$ and a plan of $2$ moves to the table followed by $2$ moves to goal supports;
give the same numbers $9$, $8$ and $8$ for $9$ blocks; and give a plan of at most $8$ moves from the
tower of $4$ blocks to the reversed tower. Every hypothesis of the theorems is proved for these
examples.
-/

namespace CSLibExtTest.Planning.BlocksWorldApproximation

open MetaMathlibExt.Complexity.NPComplete.OptimalBlocksWorldPlanning
  Cslib.Planning.BlocksWorldApproximation

/-- For every state, no block is misplaced when the goal is the initial state. -/
example {n : ℕ} (s : State n) : {b | Misplaced s s b}.ncard = 0 := by
  simp [Misplaced]

/-- From the tower of $3$ blocks to the reversed tower, the least plan has $3$ moves, the two counts
are $2$ and $2$, and some plan makes $2$ moves to the table and then $2$ moves to goal supports. -/
example : IsLeast {k | ∃ p : List (State 3), p.length = k ∧ List.IsChain Move (tower 3 :: p) ∧
        (tower 3 :: p).getLast (List.cons_ne_nil _ _) = reversedTower 3} 3 ∧
      {b | Misplaced (tower 3) (reversedTower 3) b ∧ tower 3 b ≠ none}.ncard = 2 ∧
      {b | Misplaced (tower 3) (reversedTower 3) b ∧ reversedTower 3 b ≠ none}.ncard = 2 ∧
      ∃ v p₁ p₂,
        List.IsChain (fun u w => Move u w ∧ ∃ b, w = Function.update u b none) (tower 3 :: p₁) ∧
        (tower 3 :: p₁).getLast (List.cons_ne_nil _ _) = v ∧
        List.IsChain (fun u w => Move u w ∧ ∃ b, w = Function.update u b (reversedTower 3 b))
          (v :: p₂) ∧
        (v :: p₂).getLast (List.cons_ne_nil _ _) = reversedTower 3 ∧
        p₁.length = 2 ∧ p₂.length = 2 :=
  reversed_tower 3 (by decide)

/-- From the tower of $9$ blocks to the reversed tower, the least plan has $9$ moves, the two counts
are $8$ and $8$, and some plan makes $8$ moves to the table and then $8$ moves to goal supports. -/
example : IsLeast {k | ∃ p : List (State 9), p.length = k ∧ List.IsChain Move (tower 9 :: p) ∧
        (tower 9 :: p).getLast (List.cons_ne_nil _ _) = reversedTower 9} 9 ∧
      {b | Misplaced (tower 9) (reversedTower 9) b ∧ tower 9 b ≠ none}.ncard = 8 ∧
      {b | Misplaced (tower 9) (reversedTower 9) b ∧ reversedTower 9 b ≠ none}.ncard = 8 ∧
      ∃ v p₁ p₂,
        List.IsChain (fun u w => Move u w ∧ ∃ b, w = Function.update u b none) (tower 9 :: p₁) ∧
        (tower 9 :: p₁).getLast (List.cons_ne_nil _ _) = v ∧
        List.IsChain (fun u w => Move u w ∧ ∃ b, w = Function.update u b (reversedTower 9 b))
          (v :: p₂) ∧
        (v :: p₂).getLast (List.cons_ne_nil _ _) = reversedTower 9 ∧
        p₁.length = 8 ∧ p₂.length = 8 :=
  reversed_tower 9 (by decide)

/-- From the tower of $4$ blocks to the reversed tower, some plan has at most $8$ moves. -/
example : ∃ p : List (State 4), List.IsChain Move (tower 4 :: p) ∧
    (tower 4 :: p).getLast (List.cons_ne_nil _ _) = reversedTower 4 ∧ p.length ≤ 8 := by
  obtain ⟨hs, hg, hgi⟩ := towers_acyclic 4
  obtain ⟨p, hc, hlast, hl⟩ := exists_plan_le_two_mul (tower 4) (reversedTower 4) hs hg hgi
  refine ⟨p, hc, hlast, hl.trans ?_⟩
  have := Set.ncard_le_card {b | Misplaced (tower 4) (reversedTower 4) b}
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

end CSLibExtTest.Planning.BlocksWorldApproximation
