/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicGroupSimpleEmbedding
import Mathlib.Algebra.Group.PUnit
import Mathlib.Data.Fintype.Perm

open MathlibExt.GroupTheory.PeriodicGroupSimpleEmbeddingKourovka11Problem106Wanted

-- The ambient group must be nontrivial even when the input is trivial.
private theorem trivial_input :
    ∃ (S : Type) (_ : Group S), Nontrivial S ∧ (∀ s : S, IsOfFinOrder s) ∧
      ∃ f : Unit →* S, Function.Injective f := by
  obtain ⟨S, groupS, simple, torsion, emb⟩ :=
    periodicGroupEmbedsInSimplePeriodic_holds Unit isOfFinOrder_of_finite
  exact ⟨S, groupS, simple.toNontrivial, torsion, emb⟩

-- An unrestricted product of groups of order two needs no countability assumption.
private theorem product_input (ι : Type) :
    ∃ (S : Type) (_ : Group S), IsSimpleGroup S ∧ (∀ s : S, IsOfFinOrder s) ∧
      ∃ f : (ι → Equiv.Perm Bool) →* S, Function.Injective f := by
  apply periodicGroupEmbedsInSimplePeriodic_holds
  intro x
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card (Equiv.Perm Bool), Nat.card_pos,
    funext fun i => pow_card_eq_one' (x := x i)⟩

-- The simple group is still infinite and has 2-power torsion, not just finite orders.
example {H : Type} [Group H] [Infinite H] [Group.FG H] (h : IsPGroup 2 H) :
    ∃ (S : Type) (_ : Group S), Infinite S ∧ IsSimpleGroup S ∧
      ∀ x : S, ∃ k : ℕ, x ^ (2 ^ k : ℕ) = 1 := by
  obtain ⟨S, grp, simple, two, j, hj⟩ := embedsInSimpleTwoGroup h
  exact ⟨S, grp, Infinite.of_injective j hj, simple, two⟩
