/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.SquareQuotient
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# The norm-four virtual character of the quaternion group of order eight

Map the quaternion group onto the four-group consisting of the half-turn and two
reflections of the square. The trace difference is four on one pair of inverse
order-four elements and zero elsewhere.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open QuaternionGroup BurnsidePaqb

private def kleinFn : QuaternionGroup 2 → DihedralGroup 4
  | a i => .r (2 * i)
  | xa i => .sr (2 * i)

private def kleinHom : QuaternionGroup 2 →* DihedralGroup 4 where
  toFun := kleinFn
  map_one' := by decide
  map_mul' := by decide

/-- **Order-four section character on the quaternion group.** Let $q:H\to Q_8$ be a surjection
from a finite group, and let $a$ generate the rotation subgroup of $Q_8$. There is a virtual
character $f$ of $H$, invariant under conjugation and inversion, of mean one and squared norm
four. If $f(y)\ne0$, then $q(y)\in\{a,a^{-1}\}$. The proof takes $f$ to be four on the two
fibers above $a$ and $a^{-1}$ and zero elsewhere.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§14, (14.16)–(14.20))][dade1971blocknotes]. -/
public theorem quaternion_eight_section_character {H : Type} [Group H] [Fintype H]
    (q : H →* QuaternionGroup 2) (hq : Function.Surjective q) :
    ∃ f : H → ℂ, InCharacterLattice f ∧ (∀ x y, f (x⁻¹ * y * x) = f y) ∧ (∀ x, f x⁻¹ = f x) ∧
      (Nat.card H : ℂ)⁻¹ * ∑ x, f x = 1 ∧ (Nat.card H : ℂ)⁻¹ * ∑ x, f x * f x⁻¹ = 4 ∧
      ∀ y, f y ≠ 0 → q y = a 1 ∨ q y = (a 1)⁻¹ := by
  let h (x : QuaternionGroup 2) := squareDifference (kleinHom x)
  let f (x : H) := (h (q x) : ℂ)
  have hc : ∀ x y, h (x⁻¹ * y * x) = h y := by decide
  have hi : ∀ x, h x⁻¹ = h x := by decide
  have hs : ∑ x, h x = 8 := by decide
  have ht : ∑ x, h x * h x⁻¹ = 32 := by decide
  have hu : ∀ x, h x ≠ 0 → x = a 1 ∨ x = (a 1)⁻¹ := by decide
  have hcard : Nat.card (QuaternionGroup 2) = 8 := by rw [Nat.card_eq_fintype_card, card]
  refine ⟨f, square_difference_virtual (kleinHom.comp q), fun x y ↦ ?_, fun x ↦ ?_, ?_, ?_,
    fun y hy ↦ hu _ (fun he ↦ hy (by simp [f, he]))⟩
  · simp only [f, map_mul, map_inv, hc]
  · simp only [f, map_inv, hi]
  · change (Nat.card H : ℂ)⁻¹ * ∑ x, (h (q x) : ℂ) = 1
    rw [mean_of_surjection q hq (fun y ↦ (h y : ℂ)), ← Int.cast_sum, hs, hcard]
    norm_num
  · simp only [f, map_inv]
    rw [mean_of_surjection q hq (fun x ↦ (h x : ℂ) * (h x⁻¹ : ℂ))]
    simp only [← Int.cast_mul, ← Int.cast_sum, ht, hcard]
    norm_num

end MathlibExt.GroupTheory.GlaubermanZStar
