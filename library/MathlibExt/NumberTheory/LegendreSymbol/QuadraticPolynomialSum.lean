/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# Quadratic-polynomial character sums

## References

* Ram Krishna Pandey and Anshumaan Parashar, [*On Certain Sums with Quadratic Expressions Involving the Legendre Symbol*](https://cs.uwaterloo.ca/journals/JIS/VOL21/Pandey/pandey14.tex), JIS 21 (2018), article 18.4.7, first theorem (thm1), proof lines 145–186.
-/

open Finset

namespace FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma centered_sum (hF : ringChar F ≠ 2) (d : F) :
    ∑ x : F, quadraticChar F (x ^ 2 - d) = if d = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  classical
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  by_cases hd : d = 0
  · subst d
    simp only [sub_zero, ite_true]
    have h (x : F) : quadraticChar F (x ^ 2) = 1 - if x = 0 then 1 else 0 := by
      by_cases hx : x = 0
      · simp [hx]
      · rw [quadraticChar_sq_one' hx, ite_eq_right hx, sub_zero]
    simp [h, sum_sub_distrib]
  rw [ite_eq_right hd]
  let S := (Σ x : F, {y : F // y ^ 2 = x ^ 2 - d})
  let e : S ≃ Fˣ :=
    { toFun := fun ⟨x, y, hy⟩ ↦ Units.mk0 (x - y) (fun hz ↦ hd (by
        rw [sub_eq_zero.mp hz] at hy; linear_combination hy))
      invFun := fun u ↦ ⟨(u + d / (u : F)) / 2, ⟨(d / (u : F) - u) / 2, by
        field_simp [h2, u.ne_zero]; ring⟩⟩
      left_inv := by
        rintro ⟨x, y, hy⟩
        have hxy : x - y ≠ 0 := fun hz ↦ hd (by
          rw [sub_eq_zero.mp hz] at hy; linear_combination hy)
        have hd' : d / (x - y) = x + y := (div_eq_iff hxy).mpr (by linear_combination hy)
        have hx : (x - y + d / (x - y)) / 2 = x := by rw [hd']; field_simp; ring
        have hy' : (d / (x - y) - (x - y)) / 2 = y := by rw [hd']; field_simp; ring
        apply Sigma.ext hx
        apply (Subtype.heq_iff_coe_eq ?_).2 hy'
        intro z
        change z ^ 2 = ((x - y + d / (x - y)) / 2) ^ 2 - d ↔ z ^ 2 = x ^ 2 - d
        rw [hx]
      right_inv := fun u ↦ Units.ext (by change (↑u + d / ↑u) / 2 - (d / ↑u - ↑u) / 2 = (u : F)
                                         field_simp; ring) }
  have hc := Fintype.card_congr e
  have hfiber (x : F) : (Fintype.card {y : F // y ^ 2 = x ^ 2 - d} : ℤ) =
      quadraticChar F (x ^ 2 - d) + 1 := by
    rw [← Nat.card_eq_fintype_card]
    change (Nat.card ↥{y : F | y ^ 2 = x ^ 2 - d} : ℤ) = _
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    exact quadraticChar_card_sqrts hF _
  change Fintype.card (Σ x : F, {y : F // y ^ 2 = x ^ 2 - d}) = Fintype.card Fˣ at hc
  rw [Fintype.card_sigma, Fintype.card_units] at hc
  have hp := Fintype.card_pos (α := F)
  have hh := congrArg (fun n : ℕ ↦ (n : ℤ)) hc
  push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card F)] at hh
  simp_rw [hfiber] at hh
  rw [sum_add_distrib] at hh
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hh
  omega

/-- **Quadratic character sum of a quadratic polynomial.** In a finite field of odd order $q$,
let $a\ne0$ and let $\chi$ be the quadratic character extended by zero. The sum of
$\chi(ax^2+bx+c)$ over the field is $-\chi(a)$ if $b^2-4ac\ne0$, and $(q-1)\chi(a)$ otherwise.

Source: R. K. Pandey and A. Parashar, [*On Certain Sums with Quadratic Expressions Involving the Legendre Symbol*](https://cs.uwaterloo.ca/journals/JIS/VOL21/Pandey/pandey14.tex),
JIS 21 (2018), article 18.4.7, first theorem, for prime fields; the extension-field version is
derived here. -/
public theorem sum_quadraticChar_quadratic (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) (b c : F) :
    ∑ x : F, quadraticChar F (a * x ^ 2 + b * x + c) =
      (if b ^ 2 - 4 * a * c = 0 then (Fintype.card F : ℤ) - 1 else -1) * quadraticChar F a := by
  let d := b ^ 2 - 4 * a * c
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hfour : quadraticChar F (4 : F) = 1 := by
    simpa [show (2 : F) ^ 2 = 4 by norm_num] using quadraticChar_sq_one' h2
  have he (x : F) : quadraticChar F ((2 * a * x + b) ^ 2 - d) =
      quadraticChar F (a * x ^ 2 + b * x + c) * quadraticChar F a := by
    rw [show (2 * a * x + b) ^ 2 - d = 4 * (a * x ^ 2 + b * x + c) * a by dsimp [d]; ring]
    simp [map_mul, hfour]
  have perm := (Function.Bijective.sum_comp ((AddGroup.addRight_bijective b).comp
    (mulLeft_bijective₀ (2 * a) (mul_ne_zero h2 ha))) (fun x : F ↦ quadraticChar F (x ^ 2 - d)))
  change (∑ x : F, quadraticChar F ((2 * a * x + b) ^ 2 - d)) = _ at perm
  simp_rw [he] at perm
  rw [← sum_mul, centered_sum hF] at perm
  change _ = (if d = 0 then _ else _) * _
  rw [← perm, mul_assoc, ← pow_two, quadraticChar_sq_one ha, mul_one]

end FiniteField
