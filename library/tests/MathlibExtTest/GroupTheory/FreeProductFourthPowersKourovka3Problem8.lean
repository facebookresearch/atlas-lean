/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeProductFourthPowersKourovka3Problem8
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

namespace MathlibExtTest.GroupTheory.FreeProductFourthPowersKourovka3Problem8

open MathlibExt.GroupTheory.FreeProductFourthPowersKourovka3Problem8Wanted

example : ¬ squareOfProductAvoidsFourthPowers := squareOfProductAvoidsFourthPowers_refuted

-- The refutation in existential form.
example : ∃ (α β : Type) (a : FreeGroup α) (b : FreeGroup β),
    Monoid.Coprod.inl a ∉ fourthPowerSubgroup (Monoid.Coprod (FreeGroup α) (FreeGroup β)) ∧
    Monoid.Coprod.inr b ∉ fourthPowerSubgroup (Monoid.Coprod (FreeGroup α) (FreeGroup β)) ∧
    (Monoid.Coprod.inl a * Monoid.Coprod.inr b) ^ 2 ∈
      fourthPowerSubgroup (Monoid.Coprod (FreeGroup α) (FreeGroup β)) := by
  by_contra! h
  exact squareOfProductAvoidsFourthPowers_refuted h

-- Products of fourth powers belong to the subgroup.
example {G : Type*} [Group G] (x y : G) : x ^ 4 * y ^ 4 ∈ fourthPowerSubgroup G :=
  mul_mem (Subgroup.subset_closure ⟨x, rfl⟩) (Subgroup.subset_closure ⟨y, rfl⟩)

-- The subgroup is trivial in a group of exponent four.
example : fourthPowerSubgroup (Multiplicative (ZMod 4)) = ⊥ := by
  rw [fourthPowerSubgroup, Subgroup.closure_eq_bot_iff]
  rintro _ ⟨x, rfl⟩
  rw [Set.mem_singleton_iff]
  revert x
  decide

-- In the cyclic group of order six, the square of a generator belongs to it.
example : Multiplicative.ofAdd (2 : ZMod 6) ∈ fourthPowerSubgroup (Multiplicative (ZMod 6)) :=
  Subgroup.subset_closure ⟨Multiplicative.ofAdd 2, by decide⟩

end MathlibExtTest.GroupTheory.FreeProductFourthPowersKourovka3Problem8
