/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicWeight
public import MathlibExt.AlgebraicGeometry.Internal.MotivicPole

/-!
# Orders of the elliptic weight

On the model the two conjugate weights have product `-(x+a)⁵`. Their sum is at most quadratic in
`x` and equals `a` at `x = -a`. For `v a = 1` this controls the value of a nonzero weight,
including at poles of `x`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Elliptic WithZero

variable {K : Type} [Field K]

private theorem weight_sum (a x y : K) :
    weight a x y + weight a x (-y - (1 + a) * x - a ^ 2) =
      a + (x + a) * ((2 * a - 1) + (a - 3) * (x + a)) := by
  unfold weight
  ring

private theorem paired_value (v : DV K) {a b c r w u : K} (ha : v a = 1)
    (hb : v b ≤ 1) (hc : v c ≤ 1) (hw : w ≠ 0)
    (hp : w * u = (-r) ^ 5) (hs : w + u = a + r * (b + c * r)) :
    ∃ d : K, v w = v d ^ 5 := by
  have hprod : v w * v u = v r ^ 5 := by
    rw [← map_mul, hp, map_pow, Valuation.map_neg]
  have hne : v w ≠ 0 := by
    intro h
    have he := congrArg v (mul_inv_cancel₀ hw)
    rw [map_mul, h, zero_mul, map_one] at he
    exact zero_ne_one he
  by_cases he : v w = v u
  · rw [← he, ← pow_two] at hprod
    have hr : v r ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : 5 ≠ 0)] at hprod
      exact pow_ne_zero _ hne hprod
    refine ⟨w / r ^ 2, ?_⟩
    rw [Valuation.map_div, map_pow, div_pow, eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hr)),
      ← pow_mul, Nat.mul_comm 2 5, pow_mul, ← hprod]
    rw [← pow_mul, ← pow_succ']
  have hsum : v (a + r * (b + c * r)) = max (v w) (v u) := by
    rw [← hs]
    rcases lt_or_gt_of_ne he with h | h
    · rw [v.map_add_eq_of_lt_right h, max_eq_right h.le]
    · rw [v.map_add_eq_of_lt_left h, max_eq_left h.le]
  have hr : v r ≤ 1 := by
    by_contra! h
    have hm : v (b + c * r) ≤ v r := v.map_add_le (hb.trans h.le)
      (by rw [map_mul]; exact mul_le_of_le_one_left' hc)
    have hm' : max (v w) (v u) ≤ v r ^ 2 := by
      rw [← hsum, pow_two]
      exact v.map_add_le (ha.le.trans (one_le_mul_of_one_le_of_one_le h.le h.le))
        (by rw [map_mul]; exact mul_le_mul' le_rfl hm)
    have hl := mul_le_mul' ((le_max_left _ _).trans hm') ((le_max_right _ _).trans hm')
    rw [hprod, ← pow_two, ← pow_mul] at hl
    exact (pow_lt_pow_right₀ h (by decide : 2 * 2 < 5)).not_ge hl
  have hm : v (b + c * r) ≤ 1 := v.map_add_le hb (by rw [map_mul]; exact mul_le_one' hc hr)
  have hmax : max (v w) (v u) = 1 := by
    rcases hr.eq_or_lt with h | h
    · have hl : max (v w) (v u) ≤ 1 := by
        rw [← hsum]
        exact v.map_add_le ha.le (by rw [map_mul]; exact mul_le_one' hr hm)
      by_contra hn
      have hw' := (le_max_left (v w) (v u)).trans_lt (lt_of_le_of_ne hl hn)
      have hu' := (le_max_right (v w) (v u)).trans hl
      have hlt := (mul_le_of_le_one_right' hu').trans_lt hw'
      rw [hprod, h, one_pow] at hlt
      exact lt_irrefl _ hlt
    · rw [← hsum, v.map_add_eq_of_lt_left, ha]
      rw [map_mul, ha]
      exact (mul_le_of_le_one_right' hm).trans_lt h
  rcases le_total (v w) (v u) with h | h
  · rw [max_eq_right h] at hmax
    exact ⟨r, by rw [hmax, mul_one] at hprod; exact hprod⟩
  · rw [max_eq_left h] at hmax
    exact ⟨1, by rw [hmax, map_one, one_pow]⟩

/-- For `v a = 1`, the value of a nonzero weight on the model is a fifth power of a value. -/
theorem weight_value (v : DV K) {a x y : K} (ha : v a = 1)
    (he : y ^ 2 + (1 + a) * x * y + a ^ 2 * y - (x ^ 3 + a * x ^ 2) = 0)
    (hw : weight a x y ≠ 0) : ∃ d : K, v (weight a x y) = v d ^ 5 := by
  have h₁ : v 1 ≤ 1 := (map_one v).le
  have h₂ : v (2 : K) ≤ 1 := by rw [show (2 : K) = 1 + 1 by ring]; exact v.map_add_le h₁ h₁
  have h₃ : v (3 : K) ≤ 1 := by rw [show (3 : K) = 2 + 1 by ring]; exact v.map_add_le h₂ h₁
  apply paired_value v ha _ _ hw (weight_neg he) (weight_sum a x y)
  · exact v.map_sub_le (by rw [map_mul, ha, mul_one]; exact h₂) h₁
  · exact v.map_sub_le ha.le h₃

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
