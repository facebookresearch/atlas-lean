/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.Subgroup.Finite
import MathlibExt.Combinatorics.Additive.Kneser

open MetaMathlibExt
open scoped Pointwise

-- In a finite group, Kneser's theorem gives `|s| + |t| ≤ |s + t| + |K|`.
example {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G] {s t : Finset G}
    (hs : s.Nonempty) (ht : t.Nonempty) :
    s.card + t.card ≤
      (s + t).card + Nat.card (AddAction.stabilizer G ((s + t : Finset G) : Set G)) := by
  have h := add_kneser hs ht
  have key (u : Finset G) : u.card ≤
      ((u : Set G) + (AddAction.stabilizer G ((s + t : Finset G) : Set G) : Set G)).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (Set.subset_add_left _ (AddSubgroup.zero_mem _)) (Set.toFinite _)
  have := key s
  have := key t
  omega

-- With a trivial stabilizer this is the bound `|s| + |t| - 1 ≤ |s + t|`.
example {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G] {s t : Finset G}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (hK : AddAction.stabilizer G ((s + t : Finset G) : Set G) = ⊥) :
    s.card + t.card ≤ (s + t).card + 1 := by
  have h := add_kneser hs ht
  simp only [hK, AddSubgroup.coe_bot, Set.add_singleton, add_zero, Set.image_id',
    Set.ncard_coe_finset, AddSubgroup.card_bot] at h
  exact h
