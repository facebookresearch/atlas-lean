/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SpecificGroups.QuaternionAbelianization
import Mathlib.Algebra.CharP.Two
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum

open QuaternionGroup

-- The first noncommutative case has the expected square generator.
example : commutator (QuaternionGroup 2) = Subgroup.zpowers (a 2 : QuaternionGroup 2) := by
  have h := (commutator_and_abelianization_pow_two 1 le_rfl).1
  simp only [a_one_pow, Nat.cast_ofNat] at h
  exact h

-- At Q₁₆ the witness gives four distinct cosets, each of square one, not a cyclic C₄ quotient.
example : Nat.card (Group.Abelianization (QuaternionGroup 4)) = 4 ∧
    ∀ z : Group.Abelianization (QuaternionGroup 4), z ^ 2 = 1 := by
  obtain ⟨e⟩ := (commutator_and_abelianization_pow_two 2 (by decide)).2
  refine ⟨(Nat.card_congr e.toEquiv).trans ?_, fun z ↦ ?_⟩
  · change Nat.card (ZMod 2 × ZMod 2) = 4
    rw [Nat.card_prod, Nat.card_zmod]
  · apply e.injective
    rw [map_pow, map_one, pow_two]
    change Multiplicative.ofAdd ((e z).toAdd + (e z).toAdd) = 1
    have h : (e z).toAdd + (e z).toAdd = 0 :=
      Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)
    rw [h]
    rfl
