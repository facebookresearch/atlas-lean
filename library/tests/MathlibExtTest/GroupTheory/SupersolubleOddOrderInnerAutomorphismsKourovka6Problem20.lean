/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SupersolubleOddOrderInnerAutomorphismsKourovka6Problem20
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

open MathlibExt.GroupTheory.SupersolubleOddOrderInnerAutomorphismsKourovka6Problem20Wanted

-- Inversion is an automorphism of a commutative group, and in a nontrivial group of odd order it
-- moves some element, so the group that the theorem provides is not commutative.
example : ∃ (G : Type) (_ : Group G) (_ : Finite G), Odd (Nat.card G) ∧
    ∃ a b : G, a * b ≠ b * a := by
  obtain ⟨G, _, _, hG, hodd, -, hinner⟩ := existsSupersolubleOddOrderAllAutomorphismsInner_holds
  refine ⟨G, inferInstance, inferInstance, hodd, ?_⟩
  by_contra! hcomm
  obtain ⟨g, hg⟩ := hinner { Equiv.inv G with map_mul' := fun a b => by simp [hcomm a b] }
  have h (x : G) : x = 1 := by
    have h₁ : x⁻¹ = x := by
      have h₂ : x⁻¹ = g * x * g⁻¹ := DFunLike.congr_fun hg x
      rw [h₂, hcomm g x, mul_inv_cancel_right]
    have h₂ : x ^ 2 = 1 := by rw [pow_two, ← inv_eq_iff_mul_eq_one, h₁]
    simpa [Nat.coprime_two_left.mpr hodd] using pow_gcd_eq_one.mpr ⟨h₂, pow_card_eq_one'⟩
  exact not_subsingleton G ⟨fun x y => (h x).trans (h y).symm⟩

-- The cyclic group of order `3` has an automorphism that is not inner.
example : ¬ ∀ φ : Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 3),
    ∃ g : Multiplicative (ZMod 3), φ = MulAut.conj g := by
  intro h
  obtain ⟨g, hg⟩ := h (MulEquiv.inv _)
  have hne : ∀ g : Multiplicative (ZMod 3),
      (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ ≠ g * Multiplicative.ofAdd 1 * g⁻¹ := by decide
  exact hne g (DFunLike.congr_fun hg _)
