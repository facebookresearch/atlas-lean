/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FinitelyGeneratedDivisibleGroupKourovka1Problem1
import Mathlib.GroupTheory.OrderOfElement

open MathlibExt.GroupTheory.FinitelyGeneratedDivisibleGroupKourovka1Problem1Wanted

-- A trivial group is divisible, but the target asks for a simple group, which is not trivial.
example {G : Type} [Group G] [Subsingleton G] : IsDivisibleGroup G :=
  fun _ _ _ => ⟨1, Subsingleton.elim ..⟩

-- The infinite cyclic group is not divisible: its generator has no square root.
example : ¬IsDivisibleGroup (Multiplicative ℤ) := by
  intro h
  obtain ⟨x, hx⟩ := h (Multiplicative.ofAdd 1) 2 (by decide)
  have := congrArg Multiplicative.toAdd hx
  rw [toAdd_pow, toAdd_ofAdd, two_nsmul] at this
  omega

-- A nontrivial divisible group is infinite, since `h ^ n = 1` in a group of order `n`. So the
-- target gives a finitely generated infinite simple group.
example : ∃ (G : Type) (_ : Group G), Group.FG G ∧ IsSimpleGroup G ∧ Infinite G := by
  obtain ⟨G, _, hfg, hs, hd⟩ := existsFGDivisibleSimpleGroup_holds
  refine ⟨G, _, hfg, hs, not_finite_iff_infinite.mp fun _ => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨h, rfl⟩ := hd g (Nat.card G) Nat.card_pos
  exact hg pow_card_eq_one'
