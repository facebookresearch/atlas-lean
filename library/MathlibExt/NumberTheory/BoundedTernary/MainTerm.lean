/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.PowerSum
public import MathlibExt.NumberTheory.BoundedTernary.SeriesCut
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The main terms for a convolution with the constant sequence

Take `0 ≤ s < 1` and an arithmetic function `f` vanishing above `Y`. For `Z > 0` and
`YZ ≤ X`, summing the power sum formula against `f` gives two terms involving its
Dirichlet sums through `X` at one and at `s`. After scaling the convolution sum by `1-s`,
the error is at most `Z^(-s)` times the mass of `f` at `s` through `X`.
-/

namespace MathlibExt.NumberTheory.BoundedTernary

open Real Finset ArithmeticFunction

variable (f : ArithmeticFunction ℝ) {s : ℝ} {X Y Z : ℕ}

private lemma main_identity {d : ℕ} (hd : 0 < d) (X : ℕ) (s : ℝ) :
    (d : ℝ) ^ (-s) * ((X : ℝ) / d) ^ (1-s) = (X : ℝ) ^ (1-s) * (d : ℝ) ^ (-(1 : ℝ)) := by
  have h : 0 < (d : ℝ) := by positivity
  rw [div_rpow (by positivity) h.le, sub_eq_add_neg, rpow_add h, rpow_one,
    rpow_neg_one]
  have h' := rpow_pos_of_pos h (-s)
  field_simp

/-- Let `0 ≤ s < 1`, and let `f` vanish above `Y`. If `Z ≥ 1` and `Y Z ≤ X`, the
scaled sum of the convolution with the constant-one sequence differs from
`X^(1-s)` times the sum of `f` at one plus the discrepancy at `X` times the sum
at `s`, both through `X`, by at most the mass of `f` at `s` through `X` times `Z^(-s)`. -/
public theorem main_term (hs : 0 ≤ s) (hu : s < 1)
    (hf : ∀ ⦃m⦄, Y < m → f m = 0) (hz : 0 < Z) (hx : Y * Z ≤ X) :
    |(1-s) * series (f * ↑zeta : ArithmeticFunction ℝ) s X -
      (X : ℝ) ^ (1-s) * series f 1 X - discrepancy s X * series f s X| ≤
      mass f s X * (Z : ℝ) ^ (-s) := by
  rw [series_mul, mul_sum, series, series, mul_sum, mul_sum, ← sum_sub_distrib,
    ← sum_sub_distrib, mass, series, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  obtain ⟨hd, hd'⟩ := mem_Icc.mp hd
  by_cases hy : Y < d
  · simp [hf hy]
  have h : Z ≤ X / d := (Nat.le_div_iff_mul_le hd).mpr
    (by rw [mul_comm]; exact (Nat.mul_le_mul_right _ (le_of_not_gt hy)).trans hx)
  have hb := (power_sum_quotient hs hu hd hd').trans
    (rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hz) (Nat.cast_le.mpr h) (neg_nonpos.mpr hs))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ |f d| * (d : ℝ) ^ (-s)))
  conv_rhs => rw [← abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) ^ (-s))]
  rw [← abs_mul, ← abs_mul]
  apply le_of_eq
  congr 1
  linear_combination f d * main_identity hd X s

/-- A sequence with all coefficients of absolute value at most one has mass
through positive `X` bounded by `X^(1-s) (1+log X)` at any exponent `s ≤ 1`. -/
public theorem mass_harmonic (hf : ∀ m, |f m| ≤ 1) (hu : s ≤ 1) (hx : 0 < X) :
    mass f s X ≤ (X : ℝ) ^ (1-s) * (1 + log X) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log X) (by positivity))
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
  unfold mass series
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd, hd'⟩ := mem_Icc.mp hd
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [Rat.cast_inv, Rat.cast_natCast]
  refine (mul_le_of_le_one_left (by positivity) (hf d)).trans ?_
  rw [show -s = (1-s) - 1 by ring, rpow_sub_one hd₀.ne', div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow hd₀.le (Nat.cast_le.mpr hd') (by linarith)) (by positivity)

end MathlibExt.NumberTheory.BoundedTernary
