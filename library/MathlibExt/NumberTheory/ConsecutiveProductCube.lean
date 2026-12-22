/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-!
# Cubes that are products of consecutive integers

## References

* P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=79),
  April 2018 draft, Theorem 6.2, pp. 79–80.
-/

/-- **Integral points on $y^2-y=x^3$.** Over the integers the only solutions are
$(x,y)=(0,0)$ and $(0,1)$.

Source: P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=79),
April 2018 draft, Theorem 6.2, pp. 79–80. -/
public theorem Int.sq_sub_self_eq_cube_iff (x y : ℤ) :
    y ^ 2 - y = x ^ 3 ↔ x = 0 ∧ (y = 0 ∨ y = 1) := by
  constructor
  · intro h
    have hc : IsCoprime y (y - 1) := ⟨1, -1, by ring⟩
    obtain ⟨⟨a, ha⟩, b, hb⟩ := Int.eq_pow_of_mul_eq_pow_odd hc (by decide : Odd 3)
      (show y * (y - 1) = x ^ 3 by linear_combination h)
    have hmono : StrictMono fun z : ℤ ↦ z ^ 3 := (by decide : Odd 3).strictMono_pow
    have hlt : b < a := hmono.lt_iff_lt.mp (by omega)
    have he := hmono.monotone (show b + 1 ≤ a by omega)
    change (b + 1) ^ 3 ≤ a ^ 3 at he
    have H : b = -1 ∨ b = 0 := by
      by_contra! hn
      rcases lt_or_gt_of_ne hn.2 with hl | hr
      · nlinarith [mul_pos_of_neg_of_neg hl (by omega : b + 1 < 0)]
      · nlinarith [mul_pos hr (by omega : 0 < b + 1)]
    have hy : y = 0 ∨ y = 1 := by rcases H with rfl | rfl <;> norm_num at hb <;> omega
    refine ⟨?_, hy⟩
    have hx : x ^ 3 = 0 := by rcases hy with rfl | rfl <;> linarith
    simpa using hx
  · rintro ⟨rfl, rfl | rfl⟩ <;> decide
