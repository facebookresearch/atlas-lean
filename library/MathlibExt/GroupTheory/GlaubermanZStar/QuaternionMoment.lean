/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# A ternary quadratic moment at two

The order-four character column has at most three nontrivial entries after the trivial
coefficient is removed. Restriction to the quaternion group constrains the signed degrees
modulo four. The ternary moment can then vanish only when all three defects vanish.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

private theorem half_of_twice_zero {x : ℤ} (hx : (2 : ZMod 4) * x = 0) : ∃ k : ℤ, x = 2 * k := by
  have h : (4 : ℤ) ∣ 2 * x := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by push_cast; exact hx)
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by omega⟩

private theorem descent {a b c : ℤ} (ha : (a : ZMod 4) = 1) (hb : (b : ZMod 4) = 1)
    (hc : (c : ZMod 4) = 1) (x y z : ℤ)
    (h : x ^ 2 * b * c + y ^ 2 * a * c + z ^ 2 * a * b = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  by_cases hz : x = 0 ∧ y = 0 ∧ z = 0
  · exact hz
  have hmod := congrArg (Int.castRingHom (ZMod 4)) h
  change ((x ^ 2 * b * c + y ^ 2 * a * c + z ^ 2 * a * b : ℤ) : ZMod 4) = 0 at hmod
  push_cast at hmod
  simp only [ha, hb, hc, mul_one] at hmod
  have hstep : ∀ x y z : ZMod 4, x ^ 2 + y ^ 2 + z ^ 2 = 0 →
      2 * x = 0 ∧ 2 * y = 0 ∧ 2 * z = 0 := by decide
  obtain ⟨hx, hy, hz'⟩ := hstep _ _ _ hmod
  obtain ⟨u, hu⟩ := half_of_twice_zero hx
  obtain ⟨v, hv⟩ := half_of_twice_zero hy
  obtain ⟨w, hw⟩ := half_of_twice_zero hz'
  have he : u ^ 2 * b * c + v ^ 2 * a * c + w ^ 2 * a * b = 0 := by
    rw [hu, hv, hw] at h
    apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
    linear_combination h
  obtain ⟨hu', hv', hw'⟩ := descent ha hb hc u v w he
  simp [hu, hv, hw, hu', hv', hw']
termination_by x.natAbs + y.natAbs + z.natAbs
decreasing_by
  rw [hu, hv, hw, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
  have hpos : 0 < u.natAbs + v.natAbs + w.natAbs := by
    by_contra! h
    have h₁ : u.natAbs = 0 := by omega
    have h₂ : v.natAbs = 0 := by omega
    have h₃ : w.natAbs = 0 := by omega
    exact hz (by simp [hu, hv, hw, Int.natAbs_eq_zero.mp h₁, Int.natAbs_eq_zero.mp h₂,
      Int.natAbs_eq_zero.mp h₃])
  change _ < 2 * _ + 2 * _ + 2 * _
  omega

/-- **Ternary descent for signed quaternion degrees.** Let $a,b,c,x,y,z$ be integers with
$a\equiv1+2x$, $b\equiv1+2y$, and $c\equiv1+2z$ modulo four. If
$bcx^2+acy^2+abz^2=0$, then $x=y=z=0$. The first reduction makes $x,y,z$ even and the
remaining reductions repeatedly halve them.

Source: Arithmetic alternative to the final moment calculation in [E. C. Dade,
*Character Theory Pertaining to Finite Simple Groups* (§14, Thm. 14.11)][dade1971blocknotes]. -/
public theorem quaternion_ternary_descent (a b c x y z : ℤ)
    (ha : (a : ZMod 4) = 1 + 2 * x) (hb : (b : ZMod 4) = 1 + 2 * y)
    (hc : (c : ZMod 4) = 1 + 2 * z) (he : x ^ 2 * b * c + y ^ 2 * a * c + z ^ 2 * a * b = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hmod := congrArg (Int.castRingHom (ZMod 4)) he
  change ((x ^ 2 * b * c + y ^ 2 * a * c + z ^ 2 * a * b : ℤ) : ZMod 4) = 0 at hmod
  push_cast at hmod
  rw [ha, hb, hc] at hmod
  have hstep : ∀ x y z : ZMod 4, x ^ 2 * (1 + 2 * y) * (1 + 2 * z) +
      y ^ 2 * (1 + 2 * x) * (1 + 2 * z) + z ^ 2 * (1 + 2 * x) * (1 + 2 * y) = 0 →
      2 * x = 0 ∧ 2 * y = 0 ∧ 2 * z = 0 := by decide
  obtain ⟨hx, hy, hz⟩ := hstep _ _ _ hmod
  exact descent (ha.trans (by rw [hx, add_zero])) (hb.trans (by rw [hy, add_zero]))
    (hc.trans (by rw [hz, add_zero])) x y z he

end MathlibExt.GroupTheory.GlaubermanZStar
