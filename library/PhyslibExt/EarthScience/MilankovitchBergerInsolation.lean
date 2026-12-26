/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhyslibExt.EarthScience.GlobalMeanSolarInput
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Milankovitch–Berger insolation

Compare daily insolation, annual averages and half-year energy along an elliptic orbit.

## i. Overview

A half-turn of true longitude reverses the solar declination. Reflecting
latitude instead gives exactly the same pair of inputs to the sunset
angle, including the polar cases. Kepler's area law cancels the inverse
square in the incident flux when we change variables to true longitude.
For the durations, apply Rolle's theorem to the sum of the inverse
longitude map and its reflection.

The latitude bounds specify physical latitudes. The reflection and
change of variables hold for the displayed formula at any real latitude.
Positivity of the radius is needed to interpret the global mean as an
area ratio, though the stated energy integral already uses the reduced
factor of one quarter.

## ii. Key results

- `EarthScience.milankovitch_berger_insolation`: annual mean, global
  energy and half-year comparisons on an elliptic orbit.

## iii. Table of contents

- A. Reflection of the daily geometry factor
- B. Comparing travel times on the two half-orbits
- C. Annual and half-year integrals

## iv. References

- ATLAS, *Milankovitch–Berger insolation theorem*, preamble and items 1–3.
-/

namespace EarthScience

open Real

/-! ## A. Reflection of the daily geometry factor -/

/-- The geometric part of daily insolation, with the polar-night branch
taking precedence when the Sun stays on the horizon. -/
private noncomputable def insolationGeometry (ε p l : ℝ) : ℝ :=
  let δ := arcsin (sin ε * sin l)
  let u := sin p * sin δ
  let v := cos p * cos δ
  let h := if u ≤ -v then 0 else if v ≤ u then π else arccos (-u / v)
  h * u + v * sin h

private lemma insolationGeometry_add_pi (ε p l : ℝ) :
    insolationGeometry ε p (l + π) = insolationGeometry ε (-p) l := by
  simp only [insolationGeometry, sin_add_pi, mul_neg, arcsin_neg, sin_neg, cos_neg, neg_mul]

private lemma insolationGeometry_periodic (ε p : ℝ) :
    Function.Periodic (insolationGeometry ε p) (2 * π) := by
  intro l
  rw [two_mul, ← add_assoc, insolationGeometry_add_pi, insolationGeometry_add_pi, neg_neg]

/-! ## B. Comparing travel times on the two half-orbits -/

-- Equal half-year durations force equal radii at a pair of reflected longitudes.
private lemma equal_radii_of_equal_durations (L : ℝ ≃o ℝ) {r : ℝ → ℝ} {C T : ℝ}
    (hC : 0 < C) (hT : 0 < T) (hr : ∀ l, 0 < r l)
    (hL : ∀ t, HasDerivAt L (C / (T * r (L t) ^ 2)) t)
    (heq : L.symm π - L.symm 0 = L.symm (2 * π) - L.symm π) :
    ∃ l ∈ Set.Ioo 0 π, r l = r (2 * π - l) := by
  let d (l : ℝ) := T * r l ^ 2 / C
  have hτ (l : ℝ) : HasDerivAt L.symm (d l) l := by
    have hd : HasDerivAt L (C / (T * r l ^ 2)) (L.symm l) := by
      simpa only [OrderIso.apply_symm_apply] using hL (L.symm l)
    have hn := (div_pos hC (mul_pos hT (sq_pos_of_pos (hr l)))).ne'
    have hi := HasDerivAt.of_local_left_inverse (g := L.symm)
      L.symm.continuous.continuousAt hd hn
      (Filter.Eventually.of_forall fun y => L.apply_symm_apply y)
    simpa only [inv_div, d] using hi
  let f (l : ℝ) := L.symm l + L.symm (2 * π - l)
  have hf (l : ℝ) : HasDerivAt f (d l - d (2 * π - l)) l := by
    have hsub : HasDerivAt (fun x : ℝ => 2 * π - x) (-1) l :=
      (hasDerivAt_id' l).const_sub _
    simpa only [f, Function.comp_def, mul_neg_one, sub_eq_add_neg] using
      (hτ l).fun_add ((hτ (2 * π - l)).comp l hsub)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun l => (hf l).continuousAt
  have hend : f 0 = f π := by
    simp only [f, sub_zero, show 2 * π - π = π by ring]
    linarith only [heq]
  obtain ⟨l, hl, h⟩ := exists_hasDerivAt_eq_zero (f' := fun l => d l - d (2 * π - l))
    pi_pos hc.continuousOn hend (fun l _ => hf l)
  have hsq : r l ^ 2 = r (2 * π - l) ^ 2 :=
    mul_left_cancel₀ hT.ne' ((div_left_inj₀ hC.ne').mp (sub_eq_zero.mp h))
  exact ⟨l, hl, (sq_eq_sq₀ (hr l).le (hr _).le).mp hsq⟩

-- The two cosine denominators differ by twice e sin ϖ sin l.
private lemma reflected_radii_ne {A e ϖ l : ℝ} (hA : 0 < A) (h : e * sin ϖ ≠ 0)
    (hl : l ∈ Set.Ioo 0 π) :
    A / (1 + e * cos (l - ϖ)) ≠ A / (1 + e * cos (2 * π - l - ϖ)) := by
  intro heq
  rw [show 2 * π - l - ϖ = 2 * π - (l + ϖ) by ring, cos_two_pi_sub,
    cos_sub, cos_add, div_eq_mul_inv, div_eq_mul_inv] at heq
  have hden := inv_inj.mp (mul_left_cancel₀ hA.ne' heq)
  apply mul_ne_zero h (sin_pos_of_pos_of_lt_pi hl.1 hl.2).ne'
  linarith only [hden]

/-! ## C. Annual and half-year integrals -/

/-- **Milankovitch–Berger insolation theorem.** A sphere of radius `R > 0` orbits with semimajor
axis `a > 0`, eccentricity `0 ≤ e < 1` and period `T > 0`. The flux `S₀` at `a`, obliquity `ε`
and longitude of perihelion `ϖ` are arbitrary reals. True longitude `L : ℝ → ℝ` is a strictly
increasing bijection of time with `L(T) = L(0) + 2π`. For `r = a (1 - e²) / (1 + e cos (L - ϖ))`,
assume Kepler's area law `r² dL/dt = 2π a² √(1 - e²) / T` at every real time. All angles are
in radians. Longitude is measured from the vernal equinox without reduction modulo `2π`.

For latitude `-π/2 ≤ φ ≤ π/2` and declination `δ = arcsin (sin ε sin L)`, put
`u = sin φ sin δ` and `v = cos φ cos δ`. The sunset angle `h` is zero for `u ≤ -v` (polar
night, including the Sun staying on the horizon), `π` for `u ≥ v` in the remaining polar day
case, and `arccos (-u / v)` otherwise. This avoids dividing by zero even at the poles.
With `Ψ = h u + v sin h` the daily mean at the top of the atmosphere is `Q = S₀ (a/r)² Ψ / π`.
At incident flux `F = S₀ (a/r)²`, the global mean is the intercepted power divided by the
sphere's area, `F π R² / (4π R²) = F / 4` by `EarthScience.global_mean_solar_input_eq` since
`R > 0`. For the global energy `E` on a longitude arc, integrate this mean times `4π R²`
over the corresponding time interval.

The time average of `Q` over `[0, T]` is the longitude integral of `Ψ` from `0` to `2π` times
`S₀ / (2π² √(1 - e²))`. For any real `x ≤ y`, global energy on the arc from `x` to `y` is
`π R² S₀ T / (2π √(1 - e²))` times `y - x`. The equinox-to-equinox arcs `[0, π]` and
`[π, 2π]` receive equal global energy, although their durations differ if `e sin ϖ ≠ 0`.
For all real `l`, `Ψ(φ, l + π) = Ψ(-φ, l)`. The time integral `W` of `Q` on the first arc at `φ`
equals that over the second at `-φ`, and is the integral of `Ψ` over the first arc at `φ`
times `S₀ T / (2π² √(1 - e²))`. None of the three formulas involves `ϖ` on the right.

Source: ATLAS roadmap, *Milankovitch–Berger insolation theorem* (preamble and items 1–3,
`af_fb5b8dc64a685a5fcbaec2ac` at `e1a18a5b6c6a`). The roadmap attributes items 1–3 to
M. Milankovitch (1941, chapters on annual insolation and caloric half-years) (not read; unverified)
and the daily mean to A. L. Berger (1978, pp. 2362–2367, second part on the calculation of
daily insolation) (not read; unverified). -/
public theorem milankovitch_berger_insolation (R a e T S₀ ε ϖ φ : ℝ)
    (_hR : 0 < R) (ha : 0 < a) (he : e ∈ Set.Ico 0 1) (hT : 0 < T)
    (_hφ : φ ∈ Set.Icc (-(π / 2)) (π / 2)) (L : ℝ ≃o ℝ) (hyear : L T = L 0 + 2 * π) :
    let r (l : ℝ) := a * (1 - e ^ 2) / (1 + e * cos (l - ϖ))
    let δ (l : ℝ) := arcsin (sin ε * sin l)
    let Ψ (p l : ℝ) :=
      let u := sin p * sin (δ l)
      let v := cos p * cos (δ l)
      let h := if u ≤ -v then 0 else if v ≤ u then π else arccos (-u / v)
      h * u + v * sin h
    let flux (l : ℝ) := S₀ * (a / r l) ^ 2
    let Q (p l : ℝ) := flux l / π * Ψ p l
    let E (x y : ℝ) := ∫ t in L.symm x..L.symm y, flux (L t) / 4 * (4 * π * R ^ 2)
    let W (p x y : ℝ) := ∫ t in L.symm x..L.symm y, Q p (L t)
    (∀ t : ℝ, HasDerivAt L (2 * π * a ^ 2 * √(1 - e ^ 2) / (T * r (L t) ^ 2)) t) →
      (∫ t in (0 : ℝ)..T, Q φ (L t)) / T =
        S₀ / (2 * π ^ 2 * √(1 - e ^ 2)) * (∫ l in (0 : ℝ)..2 * π, Ψ φ l) ∧
      (∀ x y : ℝ, x ≤ y → E x y =
        π * R ^ 2 * S₀ * T / (2 * π * √(1 - e ^ 2)) * (y - x)) ∧
      E 0 π = E π (2 * π) ∧
      (e * sin ϖ ≠ 0 → L.symm π - L.symm 0 ≠ L.symm (2 * π) - L.symm π) ∧
      (∀ l : ℝ, Ψ φ (l + π) = Ψ (-φ) l) ∧
      W φ 0 π = S₀ * T / (2 * π ^ 2 * √(1 - e ^ 2)) * (∫ l in (0 : ℝ)..π, Ψ φ l) ∧
      W φ 0 π = W (-φ) π (2 * π) := by
  intro r δ Ψ flux Q E W hL
  have he' : 0 < 1 - e ^ 2 := sub_pos.mpr ((sq_lt_one_iff₀ he.1).mpr he.2)
  have hs := Real.sqrt_pos.mpr he'
  have hr (l : ℝ) : 0 < r l := by
    apply div_pos (mul_pos ha he')
    linarith only [he.2, mul_le_mul_of_nonneg_left (neg_one_le_cos (l - ϖ)) he.1]
  let C := 2 * π * a ^ 2 * √(1 - e ^ 2)
  have hC : 0 < C := by unfold C; positivity
  let ω (t : ℝ) := C / (T * r (L t) ^ 2)
  have hω (t : ℝ) : 0 < ω t := div_pos hC (mul_pos hT (sq_pos_of_pos (hr _)))
  -- The substitution is valid without regularity assumptions on the sunset angle.
  have hsub (g : ℝ → ℝ) (s t : ℝ) :
      (∫ u in s..t, g (L u) * ω u) = ∫ l in L s..L t, g l :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := L) (f' := ω) (g := g) L.continuous.continuousOn
      (fun u _ => hL u) (fun u _ => (hω u).le)
  have hflux (u : ℝ) :
      flux (L u) = S₀ * T / (2 * π * √(1 - e ^ 2)) * ω u := by
    have hr' := hr (L u)
    unfold flux ω C
    field_simp
  have hQ (p s t : ℝ) :
      (∫ u in s..t, Q p (L u)) =
        S₀ * T / (2 * π ^ 2 * √(1 - e ^ 2)) * (∫ l in L s..L t, Ψ p l) := by
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    change flux (L u) / π * Ψ p (L u) = _
    rw [hflux]
    ring
  have hE (x y : ℝ) : E x y =
      π * R ^ 2 * S₀ * T / (2 * π * √(1 - e ^ 2)) * (y - x) := by
    have hw := hsub (fun _ => 1) (L.symm x) (L.symm y)
    simp only [one_mul, OrderIso.apply_symm_apply, intervalIntegral.integral_const,
      smul_eq_mul, mul_one] at hw
    unfold E
    rw [← hw, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    change flux (L u) / 4 * (4 * π * R ^ 2) = _
    rw [global_mean_solar_input_times_area, hflux]
    ring
  have hW (p x y : ℝ) : W p x y =
      S₀ * T / (2 * π ^ 2 * √(1 - e ^ 2)) * (∫ l in x..y, Ψ p l) := by
    unfold W
    rw [hQ, L.apply_symm_apply, L.apply_symm_apply]
  have hΨ (p l : ℝ) : Ψ p (l + π) = Ψ (-p) l := insolationGeometry_add_pi ε p l
  refine ⟨?_, fun x y _ => hE x y, ?_, ?_, hΨ φ, hW φ 0 π, ?_⟩
  · have hper : Function.Periodic (Ψ φ) (2 * π) := insolationGeometry_periodic ε φ
    rw [hQ, hyear, hper.intervalIntegral_add_eq (L 0) 0, zero_add]
    field_simp
  · rw [hE, hE]
    ring
  · intro h heq
    obtain ⟨l, hl, hrad⟩ := equal_radii_of_equal_durations L hC hT hr hL heq
    exact reflected_radii_ne (mul_pos ha he') h hl hrad
  · have hshift := intervalIntegral.integral_comp_add_right (a := 0) (b := π) (Ψ (-φ)) π
    simp only [hΨ, neg_neg, zero_add, ← two_mul] at hshift
    rw [hW, hW, hshift]

end EarthScience
