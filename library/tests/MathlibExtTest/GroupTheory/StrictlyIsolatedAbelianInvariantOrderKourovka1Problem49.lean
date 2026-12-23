/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.StrictlyIsolatedAbelianInvariantOrderKourovka1Problem49
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Data.ZMod.Defs

open MathlibExt.GroupTheory.StrictlyIsolatedAbelianInvariantOrderKourovka1Problem49Wanted

-- The integers form an `S`-group, and their usual order is invariant.
example : IsSGroup (Multiplicative ℤ) := by
  intro x gs h
  have hx : x ^ (gs.length + 1) = 1 := by
    simpa [Subgroup.mem_bot, mul_comm, pow_succ] using h
  have h1 : ((gs.length + 1 : ℕ) : ℤ) * x.toAdd = 0 := by
    simpa using congrArg Multiplicative.toAdd hx
  have h2 : x = 1 := by
    rcases Int.mul_eq_zero.mp h1 with h | h
    · omega
    · simpa using h
  simp [h2]

example : HasConjugationInvariantOrder (⊤ : Subgroup (Multiplicative ℤ)) := by
  refine ⟨{x | 0 ≤ x.toAdd}, by simp, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    simpa using add_nonneg ha hb
  · intro a ha hb
    simp only [Set.mem_ofPred_eq, toAdd_inv] at ha hb
    simpa using (by omega : a.toAdd = 0)
  · intro a _
    simpa using le_total 0 a.toAdd
  · intro g a ha
    simpa using ha

-- An element of order two excludes both properties, since it equals its inverse.
example : ¬ IsSGroup (Multiplicative (ZMod 2)) := by
  intro h
  have := (h (Multiplicative.ofAdd 1) [1] (by rw [Subgroup.mem_bot]; decide)).1
  rw [Subgroup.mem_bot] at this
  exact absurd this (by decide)

example : ¬ HasConjugationInvariantOrder (⊤ : Subgroup (Multiplicative (ZMod 2))) := by
  rintro ⟨P, -, -, hanti, htot, -⟩
  have h : Multiplicative.ofAdd (1 : ZMod 2) ∈ P := (htot (.ofAdd 1) trivial).elim id id
  exact absurd (hanti _ h h) (by decide)

-- The counterexample, as an existence statement.
example : ∃ (G : Type) (_ : Group G) (A : Subgroup G), IsSGroup G ∧ A.Normal ∧
    (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧ IsStrictlyIsolated A ∧
    ¬ HasConjugationInvariantOrder A := by
  have h := strictlyIsolatedAbelianNormalHasInvariantOrder_refuted
  unfold strictlyIsolatedAbelianNormalHasInvariantOrder at h
  push Not at h
  exact h
