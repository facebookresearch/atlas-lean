/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module


public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Synchronous and 3:2 spin–orbit coefficients

We bound the errors in the synchronous and 3:2 Hansen expansions at small eccentricity.

## i. Overview

Changing from mean anomaly M to eccentric anomaly E contributes the
Jacobian `dM/dE = 1 − e cos E`. Rotating the numerator by `−2E` isolates
the small phases `2e sin E` and `3e sin E`. A polynomial bound on a compact
box gives uniform remainders, so we can average the expansions over the
entire orbit.

## ii. Key results

* `EarthScience.SpinOrbit.hansen_expansions` gives both expansions with a common error constant.

## iii. Table of contents

* A. Eccentric anomaly and elementary error estimates
* B. Rotation of the numerator
* C. Uniform polynomial remainders
* D. Orbital averages

## iv. References

* ATLAS, *Goldreich–Peale spin–orbit resonance capture probability theorem*,
  the eccentric-anomaly integral and its two small-eccentricity expansions.
-/

namespace EarthScience.SpinOrbit

open Real Set

/-! ## A. Eccentric anomaly and elementary error estimates -/

/-- The spin–orbit integrand in eccentric anomaly E, including the
Jacobian of the mean anomaly with respect to E. -/
@[expose] public noncomputable def kernel (p e E : ℝ) : ℝ :=
  (1 / (1 - e * cos E)) ^ 3 *
    ((((cos E - e) / (1 - e * cos E)) ^ 2 -
        (√(1 - e ^ 2) * sin E / (1 - e * cos E)) ^ 2) *
        cos (2 * p * (E - e * sin E)) +
      2 * (√(1 - e ^ 2) * sin E / (1 - e * cos E)) *
        ((cos E - e) / (1 - e * cos E)) *
        sin (2 * p * (E - e * sin E))) *
    (1 - e * cos E)

/-- The normalized Hansen coefficient for a spin–orbit resonance p. -/
@[expose] public noncomputable def spinOrbitH (p e : ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ E in (0 : ℝ)..(2 * π), kernel p e E

private lemma bounded_error {x a b K : ℝ} (hx : 0 < x) (h : |a - b| ≤ K * x) :
    ∃ r, |r| ≤ K ∧ a = b + x * r := by
  refine ⟨(a - b) / x, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hx]
    exact (div_le_iff₀ hx).mpr h
  · field_simp
    ring

private lemma root_error {e : ℝ} (he : e ∈ Ioo 0 (1 / 2 : ℝ)) :
    ∃ r, |r| ≤ 1 ∧ √(1 - e ^ 2) = 1 - e ^ 2 / 2 + e ^ 4 * r := by
  obtain ⟨he, hhalf⟩ := he
  have hsq := sq_sqrt (show 0 ≤ 1 - e ^ 2 by nlinarith)
  have hr := sqrt_nonneg (1 - e ^ 2)
  have hle : √(1 - e ^ 2) ≤ 1 := by nlinarith
  have hsmall : 1 - √(1 - e ^ 2) ≤ e ^ 2 := by nlinarith
  apply bounded_error (by positivity)
  rw [show √(1 - e ^ 2) - (1 - e ^ 2 / 2) = -((1 - √(1 - e ^ 2)) ^ 2 / 2)
    by linarith, abs_neg, abs_of_nonneg (by positivity)]
  have hs := pow_le_pow_left₀ (sub_nonneg.mpr hle) hsmall 2
  nlinarith [sq_nonneg (e ^ 2)]

private lemma phase_error {e s k : ℝ} (he : 0 < e) (hs : |s| ≤ 1) (hk : |k| ≤ 3) :
    (∃ w, |w| ≤ 20 ∧ cos (k * e * s) = 1 - (k * e * s) ^ 2 / 2 + e ^ 4 * w) ∧
    (∃ z, |z| ≤ 20 ∧ sin (k * e * s) = k * e * s + e ^ 3 * z) := by
  have hb : |k * e * s| ≤ 3 * e := by
    rw [abs_mul, abs_mul, abs_of_pos he]
    calc
      _ ≤ 3 * e * 1 := by gcongr
      _ = _ := by ring
  constructor
  · apply bounded_error (by positivity)
    let y := k * e * s / 2
    have hy : |y| ≤ 2 * e := by
      unfold y
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hsum : |y + sin y| ≤ 4 * e :=
      (abs_add_le _ _).trans (by linarith [abs_sin_le_abs (x := y)])
    have hid : cos (k * e * s) - (1 - (k * e * s) ^ 2 / 2) =
        2 * (y - sin y) * (y + sin y) := by
      have h2 : k * e * s = 2 * y := by unfold y; ring
      rw [h2, cos_two_mul_eq_one_sub]
      ring
    rw [hid, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ 2 * ((2 * e) ^ 3 / 6) * (4 * e) := by
        have hsin := (abs_sub_sin_le y).trans (show |y| ^ 3 / 6 ≤ (2 * e) ^ 3 / 6 by gcongr)
        gcongr
      _ ≤ 20 * e ^ 4 := by linarith [show 0 ≤ e ^ 4 by positivity]
  · apply bounded_error (by positivity)
    rw [abs_sub_comm]
    calc
      _ ≤ |k * e * s| ^ 3 / 6 := abs_sub_sin_le _
      _ ≤ (3 * e) ^ 3 / 6 := by gcongr
      _ ≤ 20 * e ^ 3 := by linarith [show 0 ≤ e ^ 3 by positivity]

/-! ## B. Rotation of the numerator -/

/-- The rotated cosine amplitude including its fourth-order residual. -/
private noncomputable def realPart (e c s u : ℝ) : ℝ :=
  1 - 2 * e * c + e ^ 2 * (c ^ 2 - 2 * s ^ 2) + 2 * e ^ 3 * c * s ^ 2 + e ^ 4 * u

/-- The rotated sine amplitude including its third-order residual. -/
private noncomputable def imagPart (e c s v : ℝ) : ℝ :=
  2 * e * s - 3 * e ^ 2 * s * c + e ^ 3 * v

-- Rotate the vector of cosine and sine coefficients by -2E. Its imaginary
-- part vanishes at e = 0, so only a second-order approximation is needed there.
private lemma amplitudes {e c s : ℝ} (he : e ∈ Ioo 0 (1 / 2 : ℝ))
    (hc : |c| ≤ 1) (hs : |s| ≤ 1) (hunit : c ^ 2 + s ^ 2 = 1) :
    let X := (c - e) ^ 2 - (√(1 - e ^ 2) * s) ^ 2
    let Y := 2 * (√(1 - e ^ 2) * s) * (c - e)
    ∃ u v, |u| ≤ 20 ∧ |v| ≤ 20 ∧
      X * (c ^ 2 - s ^ 2) + Y * (2 * s * c) = realPart e c s u ∧
      Y * (c ^ 2 - s ^ 2) - X * (2 * s * c) = imagPart e c s v := by
  obtain ⟨r, hr, hroot⟩ := root_error he
  obtain ⟨he, hhalf⟩ := he
  have hdiff : |c - e| ≤ 2 := by
    apply (abs_sub _ _).trans
    rw [abs_of_pos he]
    linarith
  have hcs : |c ^ 2 - s ^ 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg c, sq_nonneg s]
  have he' : |e| ≤ 1 := by rw [abs_of_pos he]; linarith
  have hsq := sq_sqrt (show 0 ≤ 1 - e ^ 2 by nlinarith)
  dsimp only
  refine ⟨4 * c * s ^ 2 * (c - e) * r,
    s * (c ^ 2 - s ^ 2) + 2 * e * s * (c - e) * (c ^ 2 - s ^ 2) * r, ?_, ?_, ?_, ?_⟩
  · simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc
      _ ≤ (4 : ℝ) * 1 * 1 ^ 2 * 2 * 1 := by gcongr
      _ ≤ 20 := by norm_num
  · apply (abs_add_le _ _).trans
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ (1 : ℝ) * 1 + 2 * 1 * 1 * 2 * 1 * 1 := by gcongr
      _ ≤ 20 := by norm_num
  · unfold realPart
    rw [mul_pow (√(1 - e ^ 2)), hsq, hroot]
    linear_combination (c ^ 2 + s ^ 2 + 1 - 2 * e * c - e ^ 2 * s ^ 2) * hunit
  · unfold imagPart
    rw [mul_pow (√(1 - e ^ 2)), hsq, hroot]
    linear_combination (2 * e * s - e ^ 2 * s * c) * hunit

private lemma radius_lower {e : ℝ} (he : e ∈ Ioo 0 (1 / 2 : ℝ)) (E : ℝ) :
    1 / 2 < 1 - e * cos E := by
  linarith [mul_le_mul_of_nonneg_left (cos_le_one E) he.1.le, he.2]

private lemma kernel_scaled {e : ℝ} (he : e ∈ Ioo 0 (1 / 2 : ℝ)) (p E : ℝ) :
    (1 - e * cos E) ^ 4 * kernel p e E =
      ((cos E - e) ^ 2 - (√(1 - e ^ 2) * sin E) ^ 2) * cos (2 * p * (E - e * sin E)) +
      2 * (√(1 - e ^ 2) * sin E) * (cos E - e) * sin (2 * p * (E - e * sin E)) := by
  have h : 0 < 1 - e * cos E := by linarith [radius_lower he E]
  unfold kernel
  field_simp

private lemma rotated {e : ℝ} (he : e ∈ Ioo 0 (1 / 2 : ℝ)) (E : ℝ) :
    let c := cos E
    let s := sin E
    ∃ u v, |u| ≤ 20 ∧ |v| ≤ 20 ∧
      (1 - e * c) ^ 4 * kernel 1 e E =
        realPart e c s u * cos (2 * e * s) - imagPart e c s v * sin (2 * e * s) ∧
      (1 - e * c) ^ 4 * kernel (3 / 2) e E =
        (c * realPart e c s u + s * imagPart e c s v) * cos (3 * e * s) +
        (s * realPart e c s u - c * imagPart e c s v) * sin (3 * e * s) := by
  obtain ⟨u, v, hu, hv, hr, hi⟩ := amplitudes he (abs_cos_le_one E) (abs_sin_le_one E)
    (cos_sq_add_sin_sq E)
  dsimp only
  refine ⟨u, v, hu, hv, ?_, ?_⟩
  · rw [kernel_scaled he, ← hr, ← hi,
      show 2 * 1 * (E - e * sin E) = 2 * E - 2 * e * sin E by ring,
      cos_sub, sin_sub, cos_two_mul', sin_two_mul]
    ring
  · rw [kernel_scaled he, ← hr, ← hi,
      show 2 * (3 / 2) * (E - e * sin E) = 2 * E + E - 3 * e * sin E by ring,
      cos_sub, sin_sub, cos_add, sin_add, cos_two_mul', sin_two_mul]
    ring

/-! ## C. Uniform polynomial remainders -/

/-- Cubic approximation in eccentricity for the synchronous integrand. -/
private noncomputable def synchronous (e c s : ℝ) : ℝ :=
  1 + 2 * e * c + e ^ 2 * (3 * c ^ 2 - 8 * s ^ 2) +
    e ^ 3 * (4 * c ^ 3 - 20 * s ^ 2 * c)

/-- Quadratic approximation in eccentricity for the 3:2 integrand. -/
private noncomputable def threeHalves (e c s : ℝ) : ℝ :=
  c + e * (2 * c ^ 2 + 5 * s ^ 2) + e ^ 2 * (3 * c ^ 3 - 3 / 2 * s ^ 2 * c)

/-- Fourth-order residual after clearing the synchronous denominator. -/
private noncomputable def fourth (e c s u v w z : ℝ) : ℝ :=
  let A := c ^ 2 - 2 * s ^ 2 + 2 * e * c * s ^ 2 + e ^ 2 * u
  let B := 2 * s - 3 * e * s * c + e ^ 2 * v
  let P := 3 * c ^ 2 - 8 * s ^ 2
  let Q := 4 * c ^ 3 - 20 * s ^ 2 * c
  u - 2 * s ^ 2 * A + w * realPart e c s u - 2 * s * v - z * B +
    4 * c * Q - 6 * c ^ 2 * (P + e * Q) + 4 * c ^ 3 * (2 * c + e * P + e ^ 2 * Q) -
    c ^ 4 * synchronous e c s

/-- Third-order residual after clearing the 3:2 denominator. -/
private noncomputable def third (e c s u v w z : ℝ) : ℝ :=
  let A := c ^ 2 - 2 * s ^ 2 + 2 * e * c * s ^ 2 + e ^ 2 * u
  let B := -3 * s * c + e * v
  let P := 2 * c ^ 2 + 5 * s ^ 2
  let Q := 3 * c ^ 3 - 3 / 2 * s ^ 2 * c
  c * (2 * c * s ^ 2 + e * u) + s * v -
    9 / 2 * s ^ 2 * (c * (-2 * c + e * A) + s * (2 * s + e * B)) +
    e * w * (c * realPart e c s u + s * imagPart e c s v) +
    3 * s * (s * A - c * B) + z * (s * realPart e c s u - c * imagPart e c s v) +
    4 * c * Q - 6 * c ^ 2 * (P + e * Q) + (4 * c ^ 3 - e * c ^ 4) * threeHalves e c s

private lemma synchronous_identity (e c s u v w z : ℝ) :
    realPart e c s u * (1 - (2 * e * s) ^ 2 / 2 + e ^ 4 * w) -
      imagPart e c s v * (2 * e * s + e ^ 3 * z) -
      (1 - e * c) ^ 4 * synchronous e c s = e ^ 4 * fourth e c s u v w z := by
  unfold fourth synchronous realPart imagPart
  ring

private lemma threeHalves_identity (e c s u v w z : ℝ) :
    (c * realPart e c s u + s * imagPart e c s v) *
      (1 - (3 * e * s) ^ 2 / 2 + e ^ 4 * w) +
      (s * realPart e c s u - c * imagPart e c s v) * (3 * e * s + e ^ 3 * z) -
      (1 - e * c) ^ 4 * threeHalves e c s = e ^ 3 * third e c s u v w z := by
  unfold third threeHalves realPart imagPart
  ring

/-- The compact-box coordinates are e, cos E, sin E and four errors. -/
private abbrev Parameters := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

private lemma box_bound (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : Parameters =>
      f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e ∈ Ioo 0 (1 / 2 : ℝ), ∀ E u v w z : ℝ,
      |u| ≤ 20 → |v| ≤ 20 → |w| ≤ 20 → |z| ≤ 20 → |f e (cos E) (sin E) u v w z| ≤ K := by
  have h : IsCompact (Icc (-20 : ℝ) 20) := isCompact_Icc
  have hbox := h.prod (h.prod (h.prod (h.prod (h.prod (h.prod h)))))
  obtain ⟨K, hK⟩ := (hbox.image hf.abs).bddAbove
  refine ⟨|K|, abs_nonneg _, ?_⟩
  rintro e ⟨he, he'⟩ E u v w z hu hv hw hz
  apply le_trans _ (le_abs_self K)
  apply hK
  refine ⟨(e, cos E, sin E, u, v, w, z), ?_, rfl⟩
  exact ⟨⟨by linarith, by linarith⟩, abs_le.mp (by linarith [abs_cos_le_one E]),
    abs_le.mp (by linarith [abs_sin_le_one E]), abs_le.mp hu, abs_le.mp hv, abs_le.mp hw,
    abs_le.mp hz⟩

private lemma remove_radius {e E x y r : ℝ} {n : ℕ} (he : e ∈ Ioo 0 (1 / 2 : ℝ))
    (h : (1 - e * cos E) ^ 4 * x - (1 - e * cos E) ^ 4 * y = e ^ n * r)
    {K : ℝ} (hr : |r| ≤ K) : |x - y| ≤ 16 * K * e ^ n := by
  have hd : 1 / 2 ≤ 1 - e * cos E := (radius_lower he E).le
  have hp : 0 < 1 - e * cos E := by linarith
  have he' := he.1
  rw [← mul_sub] at h
  calc
    |x - y| ≤ 16 * |(1 - e * cos E) ^ 4 * (x - y)| := by
      rw [abs_mul, abs_of_pos (show 0 < (1 - e * cos E) ^ 4 by positivity)]
      have hb := pow_le_pow_left₀ (by norm_num) hd 4
      nlinarith only [mul_le_mul_of_nonneg_right hb (abs_nonneg (x - y))]
    _ = 16 * |r| * e ^ n := by rw [h, abs_mul, abs_of_pos (by positivity : 0 < e ^ n)]; ring
    _ ≤ 16 * K * e ^ n := by gcongr

private lemma kernel_estimate :
    ∃ K : ℝ, ∀ e ∈ Ioo 0 (1 / 2 : ℝ), ∀ E : ℝ,
      |kernel 1 e E - synchronous e (cos E) (sin E)| ≤ K * e ^ 4 ∧
      |kernel (3 / 2) e E - threeHalves e (cos E) (sin E)| ≤ K * e ^ 3 := by
  obtain ⟨K₄, hK₄, hb₄⟩ := box_bound fourth (by
    unfold fourth realPart synchronous
    fun_prop)
  obtain ⟨K₃, hK₃, hb₃⟩ := box_bound third (by
    unfold third realPart imagPart threeHalves
    fun_prop)
  refine ⟨16 * (K₄ + K₃), fun e he E => ?_⟩
  obtain ⟨u, v, hu, hv, h₁, h₃⟩ := rotated he E
  constructor
  · obtain ⟨⟨w, hw, hc⟩, z, hz, hs⟩ :=
      phase_error he.1 (abs_sin_le_one E) (k := 2) (by norm_num)
    apply remove_radius he (r := fourth e (cos E) (sin E) u v w z)
    · rw [h₁, hc, hs]
      exact synchronous_identity ..
    · exact (hb₄ e he E u v w z hu hv hw hz).trans (le_add_of_nonneg_right hK₃)
  · obtain ⟨⟨w, hw, hc⟩, z, hz, hs⟩ :=
      phase_error he.1 (abs_sin_le_one E) (k := 3) (by norm_num)
    apply remove_radius he (r := third e (cos E) (sin E) u v w z)
    · rw [h₃, hc, hs]
      exact threeHalves_identity ..
    · exact (hb₃ e he E u v w z hu hv hw hz).trans (le_add_of_nonneg_left hK₄)

/-! ## D. Orbital averages -/

-- One antiderivative covers the trigonometric polynomials in both expansions.
private lemma orbital_average (f : ℝ → ℝ) (a b c d : ℝ) (hf : Continuous f)
    (h : ∀ E, f E = a + b * cos E + c * (cos E ^ 2 - sin E ^ 2) +
      d * sin E ^ 2 * cos E) :
    (∫ E in (0 : ℝ)..(2 * π), f E) = 2 * π * a := by
  let F (E : ℝ) := a * E + b * sin E + c * (sin E * cos E) + d / 3 * sin E ^ 3
  have hd (E : ℝ) : HasDerivAt F (f E) E := by
    have h₁ := ((hasDerivAt_id' E).const_mul a).fun_add ((hasDerivAt_sin E).const_mul b)
    have h₂ := ((hasDerivAt_sin E).mul (hasDerivAt_cos E)).const_mul c
    have h₃ := ((hasDerivAt_sin E).pow 3).const_mul (d / 3)
    refine ((h₁.fun_add h₂).fun_add h₃).congr_deriv ?_
    rw [h]
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hf.intervalIntegrable _ _)]
  simp [F]
  ring

private lemma average_error {e : ℝ} (he : e ∈ Ioo 0 (1 / 2 : ℝ)) (p : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) {a R : ℝ}
    (havg : (∫ E in (0 : ℝ)..(2 * π), f E) = 2 * π * a)
    (hr : ∀ E, |kernel p e E - f E| ≤ R) : |spinOrbitH p e - a| ≤ R := by
  have hne (E : ℝ) : 1 - e * cos E ≠ 0 := by linarith [radius_lower he E]
  have hc : Continuous (kernel p e) := by
    unfold kernel
    fun_prop (disch := exact hne _)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
    (f := fun E => kernel p e E - f E) (C := R)
    (fun x _ => by rw [Real.norm_eq_abs]; exact hr x)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    havg, Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : 0 < 2 * π)] at hi
  unfold spinOrbitH
  rw [show 1 / (2 * π) * (∫ E in (0 : ℝ)..(2 * π), kernel p e E) - a =
      ((∫ E in (0 : ℝ)..(2 * π), kernel p e E) - 2 * π * a) / (2 * π) by
    field_simp, abs_div, abs_of_pos (by positivity : 0 < 2 * π)]
  exact (div_le_iff₀ (by positivity)).mpr hi

/-- Uniform small-eccentricity bounds for the synchronous and 3:2 Hansen
coefficients, valid on the common interval 0 < e < 1/2. -/
public theorem hansen_expansions :
    ∃ K : ℝ, ∀ e ∈ Ioo 0 (1 / 2 : ℝ),
      |spinOrbitH 1 e - (1 - 5 / 2 * e ^ 2)| ≤ K * e ^ 4 ∧
      |spinOrbitH (3 / 2) e - 7 / 2 * e| ≤ K * e ^ 3 := by
  obtain ⟨K, hK⟩ := kernel_estimate
  refine ⟨K, fun e he => ?_⟩
  constructor
  · have hf : Continuous (fun E => synchronous e (cos E) (sin E)) := by
      unfold synchronous
      fun_prop
    refine average_error he 1 hf ?_ (fun E => (hK e he E).1)
    apply orbital_average _ _ (2 * e + 4 * e ^ 3) (11 / 2 * e ^ 2) (-24 * e ^ 3) hf
    intro E
    unfold synchronous
    linear_combination (-5 / 2 * e ^ 2 + 4 * e ^ 3 * cos E) * cos_sq_add_sin_sq E
  · have hf : Continuous (fun E => threeHalves e (cos E) (sin E)) := by
      unfold threeHalves
      fun_prop
    refine average_error he (3 / 2) hf ?_ (fun E => (hK e he E).2)
    apply orbital_average _ _ (1 + 3 * e ^ 2) (-3 / 2 * e) (-9 / 2 * e ^ 2) hf
    intro E
    unfold threeHalves
    linear_combination (7 / 2 * e + 3 * e ^ 2 * cos E) * cos_sq_add_sin_sq E

end EarthScience.SpinOrbit
