/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.WordSeries.Permutations
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.TypeTags.Basic

open Multiplicative

-- A nonunit atom: multiplying by it on the bottom level is not surjective.
example : ∃ f : Multiplicative ℕ →* Equiv.Perm ((Multiplicative ℕ × Multiplicative ℕ) × ℕ),
    Function.Injective f := by
  apply WordSeries.RigidMonoid.embeds toAdd (fun _ _ => rfl)
  · intro x
    constructor
    · intro h
      have : x = 1 := toAdd.injective h
      exact this ▸ isUnit_one
    · rintro ⟨u, rfl⟩
      exact Nat.eq_zero_of_add_eq_zero_right (congrArg toAdd u.val_inv)
  · intro x _ y _ _ h
    exact ⟨ofAdd (y.toAdd - x.toAdd), toAdd.injective (Nat.add_sub_of_le h)⟩
