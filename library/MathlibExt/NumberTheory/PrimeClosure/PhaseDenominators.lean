/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic

/-!
# Rational approximants and geometric sums

For every real frequency `θ` and budget `Q ≥ 1` there is a rational `r` of denominator `q ≤ Q`
with `|θ-r| q Q ≤ 1`. For any approximation with `|θ-r| q² ≤ 1`, multiples `d θ` with
`0 < d ≤ q/2` for natural `d` stay at distance at least `1/(2q)` from the integers.
-/

open Finset Real
open scoped FourierTransform

namespace MathlibExt.NumberTheory.PrimeClosure

private theorem chord_small (x : ℝ) (hx : |x| ≤ 1 / 2) : 4 * |x| ≤ ‖(𝐞 x : ℂ) - 1‖ := by
  rw [fourierChar_apply, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, show 2 * π * x / 2 = π * x by ring]
  have h := Real.mul_le_sin (x := π * |x|) (by positivity) (by nlinarith [pi_pos])
  rw [show 2 / π * (π * |x|) = 2 * |x| by field_simp] at h
  rcases le_total 0 x with h₀ | h₀
  · rw [abs_of_nonneg h₀] at h ⊢
    exact le_trans (by linarith : 4 * x ≤ 2 * sin (π * x)) (le_abs_self _)
  · rw [abs_of_nonpos h₀] at h ⊢
    rw [mul_neg π, sin_neg] at h
    exact le_trans (by linarith : 4 * -x ≤ -(2 * sin (π * x))) (neg_le_abs _)

private theorem chord (x : ℝ) : 4 * ‖(x : UnitAddCircle)‖ ≤ ‖(𝐞 x : ℂ) - 1‖ := by
  have he : (𝐞 x : ℂ) = 𝐞 (x - round x) := by
    rw [fourierChar_apply, fourierChar_apply,
      show ↑(2 * π * x) * Complex.I = ↑(2 * π * (x - round x)) * Complex.I +
        (round x : ℂ) * (2 * (π : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [he, UnitAddCircle.norm_eq]
  exact chord_small _ (abs_sub_round x)

/-- For real frequency `x` and naturals `A ≤ B`, the geometric sum over
`[A,B)` times twice the distance from `x` to the nearest integer is at most
one in norm. This includes integral frequencies. -/
public theorem geometric_bound (x : ℝ) {A B : ℕ} (hab : A ≤ B) :
    2 * ‖(x : UnitAddCircle)‖ * ‖∑ n ∈ Ico A B, (𝐞 (x * n) : ℂ)‖ ≤ 1 := by
  have h (n : ℕ) : (𝐞 (x * n) : ℂ) = (𝐞 x : ℂ) ^ n := by
    rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, Circle.coe_pow]
  simp_rw [h]
  have hu := mul_le_mul_of_nonneg_right (chord x)
    (norm_nonneg (∑ n ∈ Ico A B, (𝐞 x : ℂ) ^ n))
  rw [mul_comm ‖(𝐞 x : ℂ) - 1‖, ← norm_mul, geom_sum_Ico_mul _ hab] at hu
  have ht := hu.trans (norm_sub_le _ _)
  rw [norm_pow, norm_pow, Circle.norm_coe, one_pow, one_pow] at ht
  linarith

/-- A reduced rational approximant `r` to a real `θ` within `1/r.den²`
separates `θ*d` from the integers by at least `1/(2*r.den)` whenever
`d` is a positive integer at most half the denominator. -/
public theorem phase_separation {θ : ℝ} {r : ℚ}
    (h : |θ - r| * (r.den : ℝ) ^ 2 ≤ 1) {d : ℕ} (hd : 0 < d) (hu : 2 * d ≤ r.den) :
    1 / (2 * (r.den : ℝ)) ≤ ‖((θ * d : ℝ) : UnitAddCircle)‖ := by
  let n := round (θ * d)
  have hh : r.num * (d : ℤ) - r.den * n ≠ 0 := by
    intro he
    have h₁ : (r.den : ℤ) ∣ r.num * (d : ℤ) := ⟨n, sub_eq_zero.mp he⟩
    rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at h₁
    have := Nat.le_of_dvd hd (r.reduced.symm.dvd_of_dvd_mul_left h₁)
    omega
  have hn : (1 : ℝ) ≤ |(r.num : ℝ) * d - r.den * n| := by exact_mod_cast Int.one_le_abs hh
  have hp : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have h₂ : (2 : ℝ) * d ≤ r.den := by exact_mod_cast hu
  have h₃ : (r.num : ℝ) * d - r.den * n = r.den * (θ * d - n) - (θ - r) * r.den * d := by
    rw [Rat.cast_def]
    field_simp
    ring
  rw [h₃] at hn
  have ht := hn.trans (abs_sub _ _)
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp, Nat.abs_cast] at ht
  have he := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ |θ - r| * r.den)
  rw [UnitAddCircle.norm_eq, div_le_iff₀ (by positivity)]
  change 1 ≤ |θ * d - n| * _
  nlinarith

/-- For every real `θ` and real budget `Q ≥ 1` there exists a rational `r` with denominator at
most `Q` and `|θ-r| r.den ≤ 1/Q`, hence `|θ-r| ≤ 1/r.den²`, by
`Real.exists_rat_abs_sub_le_and_den_le`. -/
public theorem phase_approximation (θ : ℝ) {Q : ℝ} (hQ : 1 ≤ Q) :
    ∃ r : ℚ, (r.den : ℝ) ≤ Q ∧ |θ - r| * r.den * Q ≤ 1 ∧ |θ - r| * (r.den : ℝ) ^ 2 ≤ 1 := by
  obtain ⟨r, hr, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le θ (Nat.floor_pos.mpr hQ)
  have he := (Nat.cast_le.mpr hd).trans (Nat.floor_le (by linarith : 0 ≤ Q))
  have h₀ : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hh := (le_div_iff₀ (by positivity)).mp hr
  have ht : |θ - r| * r.den * Q ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one Q).le
      (by positivity : 0 ≤ |θ - r| * r.den)]
  refine ⟨r, he, ht, ?_⟩
  rw [sq, ← mul_assoc]
  exact le_trans (by gcongr) ht

/-- For a reduced rational `r` of positive denominator, its numerator shifts the standard
character modulo the denominator to another primitive character. -/
public theorem primitive_shift (r : ℚ) [NeZero r.den] :
    (ZMod.stdAddChar (N := r.den) |>.mulShift r.num).IsPrimitive := by
  have hu : IsUnit (r.num : ZMod r.den) :=
    (ZMod.isUnit_intCast_iff_isCoprime ..).mpr (Int.isCoprime_iff_nat_coprime.mpr
      (by simpa using r.reduced.symm))
  intro x hx
  rw [AddChar.mulShift_mulShift]
  exact ZMod.isPrimitive_stdAddChar _ (hu.mul_right_eq_zero.not.mpr hx)

/-- Express the Fourier character of a real frequency `θ` at a natural
`x` using the rational part `r` of positive denominator and the drift `θ - r`. -/
public theorem split_phase (θ : ℝ) (r : ℚ) [NeZero r.den] (x : ℕ) :
    (𝐞 (θ * x) : ℂ) = ZMod.stdAddChar ((r.num : ZMod r.den) * (x : ZMod r.den)) *
      (𝐞 ((θ - r) * x) : ℂ) := by
  have h := ZMod.stdAddChar_coe (N := r.den) (r.num * x)
  push_cast at h
  rw [h, fourierChar_apply, fourierChar_apply, ← Complex.exp_add]
  congr 1
  push_cast
  rw [Rat.cast_def]
  ring

end MathlibExt.NumberTheory.PrimeClosure
