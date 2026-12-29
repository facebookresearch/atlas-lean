/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsLasjauniasUnboundedCriterion
import Mathlib.Data.ZMod.Basic
import MathlibExt.NumberTheory.LaurentSeriesConvergentProperties

/-!
# Tests for Lasjaunias's criterion for unbounded partial quotients

Over the field with $q$ elements, an irrational root $\alpha$ of
$x\alpha^{q+1} + D\alpha + x^\ell = 0$ meets the conditions of the criterion at the convergent
$0/1$ when $q - 1$ times its order exceeds $\ell + 1$. Over $\mathbb F_3$ this covers the roots of
order $2$ of $x\alpha^4 + (x^3 + 1)\alpha + x = 0$.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Lemma 8 (quoting Lasjaunias) (`integers-2026-A57-lem-8`), retracted by the authors. The library
states this lemma with one condition corrected.
-/

public section

namespace MathlibExtTest.NumberTheory
namespace LaurentSeriesBoundedPartialQuotientsLasjauniasUnboundedCriterion

open MetaMathlibExt HahnSeries

theorem small_root_unbounded {K : Type*} [Field K] [Fintype K] (ℓ : ℕ) (D : Polynomial K)
    (α : LaurentSeries K) (hα : LaurentIsIrrational α)
    (hroot : laurentInvVar K * α ^ (Fintype.card K + 1) + polyToLaurentInv D * α +
      laurentInvVar K ^ ℓ = 0)
    (hsmall : (ℓ : ℤ) + 1 < ((Fintype.card K : ℤ) - 1) * α.order) :
    ¬ LaurentHasBoundedPartialQuotients α := by
  have hq : 2 ≤ (Fintype.card K : ℤ) := by exact_mod_cast Fintype.one_lt_card (α := K)
  have hpos : 0 < α.order := by
    by_contra! h
    nlinarith
  have hx : laurentInvVar K ≠ 0 := by simp [laurentInvVar]
  have hxo : (laurentInvVar K).order = -1 := order_single one_ne_zero
  have hX : polyToLaurentInv (Polynomial.X : Polynomial K) = laurentInvVar K :=
    polyToLaurentInv_X
  have hXo : (polyToLaurentInv (Polynomial.X : Polynomial K)).order = -1 := by rw [hX, hxo]
  have hB : polyToLaurentInv (-(Polynomial.X ^ ℓ) : Polynomial K) = -laurentInvVar K ^ ℓ := by
    simp [polyToLaurentInv]
  have hαne : α ≠ 0 := by
    rintro rfl
    simp at hpos
  -- The denominator `W = x α ^ q + D` satisfies `α W = -x ^ ℓ`.
  have hW : α * (polyToLaurentInv Polynomial.X * α ^ Fintype.card K + polyToLaurentInv D) =
      -laurentInvVar K ^ ℓ := by
    rw [hX]
    linear_combination hroot
  have hWne : polyToLaurentInv Polynomial.X * α ^ Fintype.card K + polyToLaurentInv D ≠ 0 := by
    intro h
    rw [h, mul_zero] at hW
    exact neg_ne_zero.mpr (pow_ne_zero ℓ hx) hW.symm
  have hWo : (polyToLaurentInv Polynomial.X * α ^ Fintype.card K + polyToLaurentInv D).order =
      -ℓ - α.order := by
    have h := congrArg HahnSeries.order hW
    rw [order_mul hαne hWne, order_neg, order_pow, hxo, nsmul_eq_mul] at h
    linarith
  have hdiv : (α ^ Fintype.card K + polyToLaurentInv D / polyToLaurentInv Polynomial.X).order =
      1 - ℓ - α.order := by
    have h : polyToLaurentInv Polynomial.X * α ^ Fintype.card K + polyToLaurentInv D =
        polyToLaurentInv Polynomial.X *
          (α ^ Fintype.card K + polyToLaurentInv D / polyToLaurentInv Polynomial.X) := by
      have := polyToLaurentInv_ne_zero (K := K) Polynomial.X Polynomial.X_ne_zero
      field_simp
    have ho := congrArg HahnSeries.order h
    rw [order_mul (hX ▸ hx) (right_ne_zero_of_mul (h ▸ hWne)), hWo, hXo] at ho
    linarith
  -- The first two convergents and partial quotients.
  have hP : laurentConvNum α 1 = 0 := by
    rw [(laurentConv_one α).1, (laurentPartialQuotient_zero α).1]
    ext m
    rw [laurentPolyPart_coeff]
    split_ifs with hm
    · exact coeff_eq_zero_of_lt_order (by omega)
    · rfl
  have hb : (laurentPartialQuotient α 1).order = -α.order := by
    have h₁ := (LaurentConvergent.residual_order α hα 1).2
    have h₂ := (LaurentConvergent.denominator_step α hα 0).2.2.2
    rw [hP, (laurentConv_one α).2, one_mul, sub_zero] at h₁
    rw [zero_add, (laurentConv_one α).2, order_one, add_zero] at h₂
    linarith
  have hΔ : (0 : Polynomial K) * D - -(Polynomial.X ^ ℓ) * Polynomial.X =
      Polynomial.X ^ (ℓ + 1) := by ring
  refine lasjaunias_unbounded_criterion 0 (-(Polynomial.X ^ ℓ)) Polynomial.X D
    (hΔ ▸ pow_ne_zero _ Polynomial.X_ne_zero) Polynomial.X_ne_zero α hα ?_ 0 0 1
    isCoprime_one_right one_ne_zero ?_ ?_ ?_ ?_
  · rw [eq_div_iff hWne, hW, hB, polyToLaurentInv_zero, zero_mul, zero_add]
  · rw [hP, polyToLaurentInv_zero, zero_mul, mul_zero]
  · rw [hdiv, polyToLaurentInv_zero, zero_div, sub_zero]
    nlinarith
  · rw [hWo, hΔ, Polynomial.natDegree_X_pow, polyToLaurentInv_zero, zero_div, sub_zero]
    push_cast
    nlinarith
  · rw [hΔ, Polynomial.natDegree_X_pow, hb]
    push_cast
    linarith

theorem ternary_root_unbounded (α : LaurentSeries (ZMod 3)) (hα : LaurentIsIrrational α)
    (hroot : laurentInvVar (ZMod 3) * α ^ 4 +
      polyToLaurentInv (Polynomial.X ^ 3 + 1) * α + laurentInvVar (ZMod 3) = 0)
    (horder : α.order = 2) : ¬ LaurentHasBoundedPartialQuotients α :=
  small_root_unbounded 1 (Polynomial.X ^ 3 + 1) α hα (by simpa [ZMod.card] using hroot)
    (by simp [ZMod.card, horder])

end LaurentSeriesBoundedPartialQuotientsLasjauniasUnboundedCriterion
end MathlibExtTest.NumberTheory
