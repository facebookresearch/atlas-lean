/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The coefficient in the Markov equation

## References

* Keith Conrad, [*Proofs by descent*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/descent.pdf),
  22 March 2026 version, §7, Theorem 7.1, p. 18 (Frobenius and Hurwitz).
-/

namespace Int

private theorem not_markov_of_sorted {k : ℤ} (hk : 0 < k) (hk₁ : k ≠ 1) (hk₃ : k ≠ 3)
    (x y z : ℤ) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = k * x * y * z) : False := by
  have hy : 0 < y := hx.trans_le hxy
  have hz : 0 < z := hy.trans_le hyz
  -- The only case with small coefficient times least coordinate is k = 2, x = 1.
  have hkx : 4 ≤ k * x := by
    by_contra! hsmall
    have hk₂ : 2 ≤ k := by omega
    have hx₁ : x = 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk₂) hx.le]
    subst x
    simp only [mul_one] at hsmall
    have : k = 2 := by omega
    subst k
    nlinarith [sq_nonneg (y - z)]
  let t := k * x * y - z
  have hprod : t * z = x ^ 2 + y ^ 2 := by dsimp [t]; linear_combination -h
  have ht : 0 < t := pos_of_mul_pos_left (hprod ▸ by positivity) hz.le
  -- Evaluating the quadratic with roots t and z at y places t strictly below y.
  have hneg : (t - y) * (z - y) < 0 := calc
    _ = x ^ 2 + 2 * y ^ 2 - (k * x) * y ^ 2 := by dsimp [t]; linear_combination -h
    _ < 0 := by nlinarith [mul_le_mul_of_nonneg_right hkx (sq_nonneg y),
      (sq_le_sq₀ hx.le hy.le).2 hxy, sq_pos_of_pos hy]
  have hty : t < y := lt_of_not_ge fun hn ↦
    hneg.not_ge (mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hyz))
  have hyz' : y < z := lt_of_le_of_ne hyz fun he ↦ by simp [he] at hneg
  have hnew : x ^ 2 + t ^ 2 + y ^ 2 = k * x * t * y := by
    dsimp [t]; linear_combination h
  rcases le_total x t with hxt | htx
  · exact not_markov_of_sorted hk hk₁ hk₃ x t y hx hxt hty.le hnew
  · exact not_markov_of_sorted hk hk₁ hk₃ t x y ht htx hxy (by linear_combination hnew)
termination_by z.toNat
decreasing_by all_goals omega

/-- **The coefficient obstruction in the Markov equation.** For a positive integer $k$ other
than $1$ and $3$, the only integer solution of $x^2+y^2+z^2=kxyz$ is $(0,0,0)$.
See Keith Conrad, *Proofs by descent*, §7, Theorem 7.1, p. 18. -/
public theorem markov_eq_iff_eq_zero {k : ℤ} (hk : 0 < k) (hk₁ : k ≠ 1) (hk₃ : k ≠ 3)
    (x y z : ℤ) : x ^ 2 + y ^ 2 + z ^ 2 = k * x * y * z ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hzero : x = 0 ∨ y = 0 ∨ z = 0
    · rcases hzero with rfl | rfl | rfl <;> simp_all [sq_nonneg, add_eq_zero_iff_of_nonneg]
    exfalso
    push Not at hzero
    have heq : |x| ^ 2 + |y| ^ 2 + |z| ^ 2 = k * |x| * |y| * |z| := by
      rw [sq_abs, sq_abs, sq_abs, ← abs_of_pos hk, ← abs_mul, ← abs_mul, ← abs_mul, ← h,
        abs_of_nonneg (by positivity)]
    have hp := not_markov_of_sorted hk hk₁ hk₃
    obtain ⟨hx, hy, hz⟩ := hzero
    have hxp := abs_pos.mpr hx
    have hyp := abs_pos.mpr hy
    have hzp := abs_pos.mpr hz
    rcases le_total |x| |y| with hxy | hyx <;>
      rcases le_total |x| |z| with hxz | hzx <;>
      rcases le_total |y| |z| with hyz | hzy <;>
      first | exact hp _ _ _ hxp hxy hyz heq
            | apply hp _ _ _ hxp hxz hzy; linear_combination heq
            | apply hp _ _ _ hyp hyx hxz; linear_combination heq
            | apply hp _ _ _ hyp hyz hzx; linear_combination heq
            | apply hp _ _ _ hzp hzx hxy; linear_combination heq
            | apply hp _ _ _ hzp hzy hyx; linear_combination heq
  · rintro ⟨rfl, rfl, rfl⟩; simp

end Int
