/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume flux of a self-similar pure plume

The top-hat balances determine the coefficient and the height exponent of volume flux.

## i. Overview

A steady axisymmetric plume rises in a homogeneous fluid at rest. On each disk of radius
`R z`, the top-hat profiles have uniform upward speed `w z` and buoyancy `b z`. Ambient
fluid enters at speed `α * w z`. The three balances govern volume flux `Q`, specific
momentum flux `M` and buoyancy flux `B` above the ideal point source.

For power-law radius and speed with exponents `r` and `s`, the flux exponents are
`p = 2*r + s` and `q = 2*r + 2*s`. The balances force `p R = 2αz` and
`q π R² w³ = F₀ z`. Matching powers gives `r = 1` and `s = -1/3`. Cubing the
volume flux then determines its normalization without approximating any fractional powers.

## ii. Key results

- `EarthScience.purePlume_volumeFlux_of_buoyancy_limit` derives the law with only the
  source limit of the buoyancy flux.
- `EarthScience.purePlume_volumeFlux` gives the law with all three point-source limits.

## iii. Table of contents

- A. Power laws and conserved buoyancy flux
- B. Volume flux of a pure plume

## iv. References

- [C. D. McConnochie, C. Cenedese and J. N. McElwaine,
  *Entrainment into particle-laden turbulent plumes*, arXiv:2109.01240v2
  (p. 2, (2)–(4), p. 7, (14), and p. 8, constant entrainment)][mcconnochie2021entrainment].
- [B. Cushman-Roisin, *Environmental Fluid Mechanics: Plumes & Thermals*,
  Dartmouth ENGS 151 (Spring 2026, pp. 3–4, homogeneous balances and similarity powers,
  and p. 5, source data only)][cushman2026plumes].
-/

open Filter Real Topology

namespace EarthScience

/-! ## A. Power laws and conserved buoyancy flux -/

/-- The derivative of a power law requires its formula only near the positive height. -/
private lemma power_derivative {f : ℝ → ℝ} {c p z : ℝ}
    (h : ∀ t : ℝ, 0 < t → f t = c * t ^ p) (hz : 0 < z) :
    HasDerivAt f (p * f z / z) z := by
  have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hz.ne')).const_mul c
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hz] with t ht using h t ht
  · rw [Real.rpow_sub_one hz.ne', h z hz]
    ring

/-- A power law that agrees with a positive multiple of height has exponent one. -/
private lemma exponent_one {c p k : ℝ} (hk : 0 < k)
    (h : ∀ t : ℝ, 0 < t → k * t = c * t ^ p) : p = 1 := by
  have hd := power_derivative (f := fun t => k * t) h zero_lt_one
  apply mul_right_cancel₀ hk.ne'
  simpa using hd.unique (hasDerivAt_const_mul k)

/-- Radius squared times a speed power covers the two fluxes and the momentum balance. -/
private lemma flux_power {R w : ℝ → ℝ} {cR cw r s z : ℝ}
    (hR : R z = cR * z ^ r) (hw : w z = cw * z ^ s) (hz : 0 < z) (n : ℕ) :
    π * R z ^ 2 * w z ^ n = π * cR ^ 2 * cw ^ n * z ^ (2 * r + n * s) := by
  rw [hR, hw, Real.rpow_add hz, mul_comm (n : ℝ) s, Real.rpow_mul_natCast hz.le,
    show 2 * r = r * (↑(2 : ℕ) : ℝ) by norm_num [mul_comm], Real.rpow_mul_natCast hz.le]
  ring

/-- A zero derivative above the source propagates the right-hand limit to every height. -/
private lemma buoyancy_flux_eq {B : ℝ → ℝ} {F₀ z : ℝ}
    (hB₀ : Tendsto B (𝓝[>] 0) (𝓝 F₀))
    (hdB : ∀ t : ℝ, 0 < t → HasDerivAt B 0 t) (hz : 0 < z) :
    B z = F₀ := by
  have he : (fun _ : ℝ => B z) =ᶠ[𝓝[>] 0] B := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun y hy => (hdB y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hdB y hy).deriv) hz ht
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' he) hB₀

/-- Cubing the proposed coefficient clears the five real powers with denominator three. -/
private lemma volume_flux_cube {α F₀ z : ℝ} (hα : 0 < α) (hF : 0 < F₀) (hz : 0 < z) :
    (6 / 5 * (9 / 10 : ℝ) ^ (1 / 3 : ℝ) * π ^ (2 / 3 : ℝ) *
      α ^ (4 / 3 : ℝ) * F₀ ^ (1 / 3 : ℝ) * z ^ (5 / 3 : ℝ)) ^ 3 =
      3 / 4 * π ^ 2 * F₀ * z * (6 / 5 * α * z) ^ 4 := by
  have h9 : (0 : ℝ) ≤ 9 / 10 := by norm_num
  simp only [mul_pow, ← Real.rpow_mul_natCast h9, ← Real.rpow_mul_natCast pi_pos.le,
    ← Real.rpow_mul_natCast hα.le, ← Real.rpow_mul_natCast hF.le,
    ← Real.rpow_mul_natCast hz.le]
  norm_num
  ring

/-! ## B. Volume flux of a pure plume -/

/-- **Volume flux from a single source limit.** Let the radius `R` and speed `w` be power laws
with positive coefficients on `z > 0`. Suppose the fluxes `Q = π R² w`, `M = π R² w²` and
`B = Q b` satisfy `Q' = 2π R α w`, `M' = π R² b` and `B' = 0` there, with constant `α > 0`.
If `B` tends to `F₀ > 0` from the right at zero, then the volume flux at every positive
height is `(6/5) (9/10)^(1/3) π^(2/3) α^(4/3) F₀^(1/3) z^(5/3)`.
This implication with only one source limit is derived here from the top-hat balances.

Source: [C. D. McConnochie, C. Cenedese and J. N. McElwaine, *Entrainment into
particle-laden turbulent plumes*, arXiv:2109.01240v2
(p. 2, (2)–(4))][mcconnochie2021entrainment]. -/
public lemma purePlume_volumeFlux_of_buoyancy_limit
    {R w b Q M B : ℝ → ℝ} {cR cw r s α F₀ : ℝ}
    (hcR : 0 < cR) (hcw : 0 < cw) (hα : 0 < α) (hF : 0 < F₀)
    (hR : ∀ z : ℝ, 0 < z → R z = cR * z ^ r)
    (hw : ∀ z : ℝ, 0 < z → w z = cw * z ^ s)
    (hQ : ∀ z : ℝ, 0 < z → Q z = π * R z ^ 2 * w z)
    (hM : ∀ z : ℝ, 0 < z → M z = π * R z ^ 2 * w z ^ 2)
    (hB : ∀ z : ℝ, 0 < z → B z = Q z * b z)
    (hB₀ : Tendsto B (𝓝[>] 0) (𝓝 F₀))
    (hdQ : ∀ z : ℝ, 0 < z → HasDerivAt Q (2 * π * R z * α * w z) z)
    (hdM : ∀ z : ℝ, 0 < z → HasDerivAt M (π * R z ^ 2 * b z) z)
    (hdB : ∀ z : ℝ, 0 < z → HasDerivAt B 0 z)
    {z : ℝ} (hz : 0 < z) :
    Q z = 6 / 5 * (9 / 10 : ℝ) ^ (1 / 3 : ℝ) * π ^ (2 / 3 : ℝ) *
      α ^ (4 / 3 : ℝ) * F₀ ^ (1 / 3 : ℝ) * z ^ (5 / 3 : ℝ) := by
  have hRpos (t : ℝ) (ht : 0 < t) : 0 < R t := by
    rw [hR t ht]
    exact mul_pos hcR (Real.rpow_pos_of_pos ht _)
  have hwpos (t : ℝ) (ht : 0 < t) : 0 < w t := by
    rw [hw t ht]
    exact mul_pos hcw (Real.rpow_pos_of_pos ht _)
  -- Multiply the volume balance by height and cancel the positive factor π R w.
  have hvol (t : ℝ) (ht : 0 < t) : (2 * r + s) * R t = 2 * α * t := by
    have hpow (y : ℝ) (hy : 0 < y) : Q y = π * cR ^ 2 * cw * y ^ (2 * r + s) := by
      rw [hQ y hy]
      simpa using flux_power (hR y hy) (hw y hy) hy 1
    have h := (power_derivative hpow ht).unique (hdQ t ht)
    rw [div_eq_iff ht.ne', hQ t ht] at h
    apply mul_right_cancel₀ (mul_pos (mul_pos pi_pos (hRpos t ht)) (hwpos t ht)).ne'
    linear_combination h
  -- Multiplication by the speed turns the buoyancy force into buoyancy flux.
  have hmom (t : ℝ) (ht : 0 < t) :
      (2 * r + 2 * s) * (π * R t ^ 2 * w t ^ 3) = F₀ * t := by
    have hpow (y : ℝ) (hy : 0 < y) : M y = π * cR ^ 2 * cw ^ 2 * y ^ (2 * r + 2 * s) := by
      rw [hM y hy]
      simpa using flux_power (hR y hy) (hw y hy) hy 2
    have h := (power_derivative hpow ht).unique (hdM t ht)
    rw [div_eq_iff ht.ne', hM t ht] at h
    rw [← buoyancy_flux_eq hB₀ hdB ht, hB t ht, hQ t ht]
    linear_combination w t * h
  have hr : r = 1 := by
    apply exponent_one (c := (2 * r + s) * cR) (mul_pos zero_lt_two hα)
    intro t ht
    rw [← hvol t ht, hR t ht, mul_assoc]
  have hrs : 2 * r + 3 * s = 1 := by
    apply exponent_one (c := (2 * r + 2 * s) * (π * cR ^ 2 * cw ^ 3)) hF
    intro t ht
    rw [← hmom t ht, flux_power (hR t ht) (hw t ht) ht 3]
    norm_num [mul_assoc]
  have hrad : R z = 6 / 5 * α * z := by
    have h := hvol z hz
    rw [show 2 * r + s = 5 / 3 by linarith] at h
    linarith
  have hm := hmom z hz
  rw [show 2 * r + 2 * s = 4 / 3 by linarith] at hm
  have hpos : 0 < Q z := by
    rw [hQ z hz]
    exact mul_pos (mul_pos pi_pos (pow_pos (hRpos z hz) _)) (hwpos z hz)
  apply (pow_left_inj₀ hpos.le (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
  rw [volume_flux_cube hα hF hz, ← hrad, hQ z hz]
  linear_combination (3 / 4 * π ^ 2 * R z ^ 4) * hm

/-- **Volume flux of a self-similar pure plume.** Above a point source in a still homogeneous
fluid, let the top-hat radius `R` and upward speed `w` be power laws with positive coefficients.
On `z > 0`, let `Q = π R² w`, `M = π R² w²` and `B = Q b` satisfy `Q' = 2π R α w`,
`M' = π R² b` and `B' = 0`, with constant entrainment coefficient `α > 0`. If `(Q, M, B)`
tends to `(0, 0, F₀)` as height decreases to zero, with `F₀ > 0`, then at every positive height
`Q = (6/5) (9/10)^(1/3) π^(2/3) α^(4/3) F₀^(1/3) z^(5/3)`.

The model uses `b` as buoyancy on positive heights, equal to gravitational acceleration
times fractional density deficit in the Boussinesq regime. It imposes no pointwise density
or regularity condition at the origin. The hypotheses `_hQ₀` and `_hM₀` retain the source
convention. The balances and power laws force the height exponents of `Q` and `M` to be
`5/3` and `4/3`, so these two fluxes already vanish in the limit.

Source: [C. D. McConnochie, C. Cenedese and J. N. McElwaine, *Entrainment into
particle-laden turbulent plumes*, arXiv:2109.01240v2 (p. 2, (2)–(4), and p. 7,
(14), p. 8, constant entrainment)][mcconnochie2021entrainment] and [B. Cushman-Roisin,
*Environmental Fluid Mechanics: Plumes & Thermals*, Dartmouth ENGS 151 (Spring 2026,
pp. 3–4, balances and similarity powers, p. 5, only the source convention from the
stratified model)][cushman2026plumes]. -/
public theorem purePlume_volumeFlux
    {R w b Q M B : ℝ → ℝ} {cR cw r s α F₀ : ℝ}
    (hcR : 0 < cR) (hcw : 0 < cw) (hα : 0 < α) (hF : 0 < F₀)
    (hR : ∀ z : ℝ, 0 < z → R z = cR * z ^ r)
    (hw : ∀ z : ℝ, 0 < z → w z = cw * z ^ s)
    (hQ : ∀ z : ℝ, 0 < z → Q z = π * R z ^ 2 * w z)
    (hM : ∀ z : ℝ, 0 < z → M z = π * R z ^ 2 * w z ^ 2)
    (hB : ∀ z : ℝ, 0 < z → B z = Q z * b z)
    (_hQ₀ : Tendsto Q (𝓝[>] 0) (𝓝 0))
    (_hM₀ : Tendsto M (𝓝[>] 0) (𝓝 0))
    (hB₀ : Tendsto B (𝓝[>] 0) (𝓝 F₀))
    (hdQ : ∀ z : ℝ, 0 < z → HasDerivAt Q (2 * π * R z * α * w z) z)
    (hdM : ∀ z : ℝ, 0 < z → HasDerivAt M (π * R z ^ 2 * b z) z)
    (hdB : ∀ z : ℝ, 0 < z → HasDerivAt B 0 z)
    {z : ℝ} (hz : 0 < z) :
    Q z = 6 / 5 * (9 / 10 : ℝ) ^ (1 / 3 : ℝ) * π ^ (2 / 3 : ℝ) *
      α ^ (4 / 3 : ℝ) * F₀ ^ (1 / 3 : ℝ) * z ^ (5 / 3 : ℝ) :=
  purePlume_volumeFlux_of_buoyancy_limit hcR hcw hα hF hR hw hQ hM hB hB₀ hdQ hdM hdB hz

end EarthScience
