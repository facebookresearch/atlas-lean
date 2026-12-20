/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.HannaNeumannConjecture

/-! # Boundary cases of the signed Hanna Neumann inequality -/

open MathlibExt.GroupTheory.HannaNeumannConjectureAMR10Problem0301Wanted

-- The factor on the right is one, not two, for two rank-two subgroups.
example (α : Type) (A B : Subgroup (FreeGroup α))
    [Group.FG A] [Group.FG B] [Group.FG ↥(A ⊓ B)] (ha : A ≠ ⊥) (hb : B ≠ ⊥)
    (ra : Group.rank A = 2) (rb : Group.rank B = 2) : Group.rank ↥(A ⊓ B) ≤ 2 := by
  have hi := hannaNeumannInequality_holds α A B ha hb
  rw [ra, rb] at hi
  omega

-- Check the theorem's left side in ℤ before rewriting the intersection rank to zero.
-- A cast of truncated natural subtraction would not have this type.
example (α : Type) (A B : Subgroup (FreeGroup α))
    [Group.FG A] [Group.FG B] [Group.FG ↥(A ⊓ B)] (ha : A ≠ ⊥) (hb : B ≠ ⊥)
    (hr : Group.rank ↥(A ⊓ B) = 0) :
    (-1 : ℤ) ≤ ((Group.rank A : ℤ) - 1) * ((Group.rank B : ℤ) - 1) := by
  have signed : (Group.rank ↥(A ⊓ B) : ℤ) - 1 ≤
      ((Group.rank A : ℤ) - 1) * ((Group.rank B : ℤ) - 1) :=
    hannaNeumannInequality_holds α A B ha hb
  simpa only [hr, Nat.cast_zero, zero_sub] using signed
