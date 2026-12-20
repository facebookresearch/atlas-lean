/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Sharpness of Hurwitz's approximation constant

## References

* Elias Dubno, [*Approximation of irrationals by rationals*](https://metaphor.ethz.ch/x/2020/fs/401-3110-20L/ex/Lecture_Elias.pdf#page=4),
  12 March 2020, Theorem 2.1(ii), pp. 4–6.
-/

namespace Real

open scoped goldenRatio

private theorem golden_norm_bound (p q : ℤ) (hq : 0 < q) :
    1 ≤ (q : ℝ) ^ 2 * |φ - p / q| * |ψ - p / q| := by
  have hq₀ : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hid : (q : ℝ) ^ 2 * (φ - p / q) * (ψ - p / q) = ((p ^ 2 - p * q - q ^ 2 : ℤ) : ℝ) := by
    push_cast
    calc
      _ = ((q : ℝ) * φ - p) * (q * ψ - p) := by field_simp
      _ = _ := by linear_combination (q : ℝ) ^ 2 * goldenRatio_mul_goldenConj -
        (p : ℝ) * q * goldenRatio_add_goldenConj
  have hφ := goldenRatio_irrational.ne_rat ((p : ℚ) / q)
  have hψ := goldenConj_irrational.ne_rat ((p : ℚ) / q)
  push_cast at hφ hψ
  have hN : p ^ 2 - p * q - q ^ 2 ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hid
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq₀) (sub_ne_zero.mpr hφ))
      (sub_ne_zero.mpr hψ) hid
  have h := Int.one_le_abs hN
  have h' := congrArg abs hid
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), ← Int.cast_abs] at h'
  rw [h']; exact_mod_cast h

/-- **Sharpness of Hurwitz's constant at the golden ratio.** Let $\varphi=(1+\sqrt5)/2$.
For every real $c>\sqrt5$, only finitely many integer pairs $(p,q)$ with $q>0$ satisfy
$|\varphi-p/q|<1/(cq^2)$.

Source: Elias Dubno, [*Approximation of irrationals by rationals*](https://metaphor.ethz.ch/x/2020/fs/401-3110-20L/ex/Lecture_Elias.pdf#page=4),
12 March 2020, Theorem 2.1(ii) and its golden-ratio witness, pp. 4–6. -/
public theorem finite_goldenRatio_approximants {c : ℝ} (hc : Real.sqrt 5 < c) :
    {z : ℤ × ℤ | 0 < z.2 ∧ |φ - (z.1 : ℝ) / z.2| < 1 / (c * (z.2 : ℝ) ^ 2)}.Finite := by
  obtain ⟨M : ℕ, hM⟩ := exists_nat_gt (1 / (c - Real.sqrt 5))
  refine ((Set.finite_Icc (-(3 * (M : ℤ))) (3 * (M : ℤ))).prod
    (Set.finite_Icc (1 : ℤ) (M : ℤ))).subset ?_
  rintro ⟨p, q⟩ ⟨hq, he⟩
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hc₁ : 1 < c := by
    have h := Real.sqrt_lt_sqrt (show (1 : ℝ) ≥ 0 by norm_num) (show (1 : ℝ) < 5 by norm_num)
    simpa using h.trans hc
  have hq₀ : (0 : ℝ) < q := by positivity
  let t := (p : ℝ) / q
  change |φ - t| < _ at he
  have hu := (lt_div_iff₀ (by positivity : 0 < c * (q : ℝ) ^ 2)).mp he
  have hn := golden_norm_bound p q hq
  change 1 ≤ (q : ℝ) ^ 2 * |φ - t| * |ψ - t| at hn
  have hconj : c < |ψ - t| := by
    by_contra! hle
    nlinarith [mul_le_mul_of_nonneg_left hle (mul_nonneg (sq_nonneg (q : ℝ)) (abs_nonneg (φ-t)))]
  have htri : |ψ - t| ≤ Real.sqrt 5 + |φ - t| := by
    calc |ψ - t| ≤ |ψ - φ| + |φ - t| := abs_sub_le ..
      _ = _ := by rw [abs_sub_comm ψ φ, goldenRatio_sub_goldenConj, abs_of_nonneg (sqrt_nonneg _)]
  have hlow : c - Real.sqrt 5 < |φ - t| := by linarith
  have hq_sq : (q : ℝ) ≤ c * (q : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hc₁.le (sq_nonneg (q : ℝ)),
      mul_nonneg hq₀.le (sub_nonneg.mpr hq₁)]
  have hq_bound : (q : ℝ) < M := by
    apply lt_trans _ hM
    apply (lt_div_iff₀ (sub_pos.mpr hc)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlow.le hq₀.le,
      mul_le_mul_of_nonneg_left hq_sq (abs_nonneg (φ-t))]
  have hsmall : |φ - t| < 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (hq₁.trans hq_sq) (abs_nonneg (φ-t))]
  have ht : -3 < t ∧ t < 3 := by
    have := abs_lt.mp hsmall
    constructor <;> linarith [goldenRatio_pos, goldenRatio_lt_two]
  have hcancel : t * q = p := div_mul_cancel₀ _ hq₀.ne'
  have hl := mul_lt_mul_of_pos_right ht.1 hq₀
  have hr := mul_lt_mul_of_pos_right ht.2 hq₀
  change (_ ≤ p ∧ p ≤ _) ∧ _ ≤ q ∧ q ≤ _
  exact ⟨⟨by exact_mod_cast (show -(3 * (M : ℝ)) ≤ (p : ℝ) by linarith),
    by exact_mod_cast (show (p : ℝ) ≤ 3 * (M : ℝ) by linarith)⟩,
    by omega, by exact_mod_cast hq_bound.le⟩

end Real
