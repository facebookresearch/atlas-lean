/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Diffusion-limited droplet growth

## i. Overview

In the diffusion-limited droplet model `r * r' = K*S`, `r(t) = sqrt(r0^2 + 2*K*S*t)`
satisfies the algebraic and calculus identities `r(t)^2 = r0^2 + 2*K*S*t` when
`r0^2 + 2*K*S*t >= 0`, `(r^2)' = 2*K*S` when `r0^2 + 2*K*S*t > 0`, and
`r' = K*S / r(t)` when `r(t) > 0` for all real `r0, K, S, t` (in the physical model
`r0 > 0` and `K >= 0`). Curvature, solute, and ventilation effects are ignored;
there is no zero-radius continuation.

Conventions: `S` is the ambient supersaturation over a flat water surface
(saturation ratio minus one) as a signed fraction, so `S > 0` grows the
droplet and `S < 0` (subsaturated air) evaporates it. `K` is the growth
coefficient combining vapour diffusion to the droplet and conduction of the
released latent heat away from it; it is positive for real droplets and is
held constant (fixed temperature and pressure). Integrating `r * r' = K*S`
from `r(0) = r0` gives the parabolic growth law `r^2 = r0^2 + 2*K*S*t`.

## ii. Key results

- `EarthScience.radius_sq`: `(r(t))^2 = r0^2 + 2*K*S*t` when `r0^2 + 2*K*S*t >= 0`.
- `EarthScience.radius_sq_hasDerivAt`: `(r^2)' = 2*K*S` at `t` with `r0^2 + 2*K*S*t > 0`.
- `EarthScience.radius_hasDerivAt`: `r' = K*S / r(t)` when `r(t) > 0`.
- `EarthScience.no_supersaturation`: `S = 0` keeps `r = r0`.

## iii. Table of contents

- A. Main results

## iv. References

- R. R. Rogers and M. K. Yau, *A Short Course in Cloud Physics*, 3rd ed.,
  Pergamon Press, 1989, Chapter 7 (droplet growth by condensation: the
  diffusional growth law with `r * dr/dt` proportional to the
  supersaturation once the curvature and solute terms are neglected, and its
  parabolic solution `r^2 = r0^2 + 2*K*S*t` for constant supersaturation).
-/

@[expose] public section

namespace EarthScience


/-- Diffusion-limited droplet growth: for any real `r0, K, S, t` with
`r0^2 + 2*K*S*t >= 0`, `r(t) = sqrt(r0^2 + 2*K*S*t)` satisfies
`r(t)^2 = r0^2 + 2*K*S*t` (in the physical model `r0 > 0` and `K >= 0`). -/
theorem radius_sq {r0 K S t : ℝ}
    (h : 0 ≤ r0 ^ 2 + 2 * K * S * t) :
    (Real.sqrt (r0 ^ 2 + 2 * K * S * t)) ^ 2 = r0 ^ 2 + 2 * K * S * t := by
  exact Real.sq_sqrt h

/-- Diffusion-limited droplet growth: for any real `r0, K, S` and every `t` with
`r0^2 + 2*K*S*t > 0`, the squared radius has derivative `2*K*S` (in the physical
model `r0 > 0` and `K >= 0`). -/
theorem radius_sq_hasDerivAt {r0 K S : ℝ} (t : ℝ)
    (hpos : 0 < r0 ^ 2 + 2 * K * S * t) :
    HasDerivAt (fun t => (Real.sqrt (r0 ^ 2 + 2 * K * S * t)) ^ 2) (2 * K * S) t := by
  have hinner : HasDerivAt (fun t => r0 ^ 2 + 2 * K * S * t) (2 * K * S) t :=
    (hasDerivAt_const_mul (2 * K * S)).const_add (r0 ^ 2)
  have hcont : ContinuousAt (fun t => r0 ^ 2 + 2 * K * S * t) t := hinner.continuousAt
  have heq : (fun t => (Real.sqrt (r0 ^ 2 + 2 * K * S * t)) ^ 2)
      =ᶠ[nhds t] (fun t => r0 ^ 2 + 2 * K * S * t) := by
    filter_upwards [hcont.eventually (Ioi_mem_nhds hpos)] with x hx
    exact Real.sq_sqrt (le_of_lt hx)
  exact hinner.congr_of_eventuallyEq heq

/-- Diffusion-limited droplet growth: for any real `r0, K, S` and any `t` with
`r(t) = sqrt(r0^2 + 2*K*S*t) > 0`, `HasDerivAt r (K*S / r(t)) t`, i.e.
`r(t) * r'(t) = K*S` (in the physical model `r0 > 0` and `K >= 0`). -/
theorem radius_hasDerivAt {r0 K S : ℝ} (t : ℝ)
    (hr : 0 < Real.sqrt (r0 ^ 2 + 2 * K * S * t)) :
    HasDerivAt (fun t => Real.sqrt (r0 ^ 2 + 2 * K * S * t))
      (K * S / Real.sqrt (r0 ^ 2 + 2 * K * S * t)) t := by
  have hne : Real.sqrt (r0 ^ 2 + 2 * K * S * t) ≠ 0 := ne_of_gt hr
  have harg : r0 ^ 2 + 2 * K * S * t ≠ 0 := by
    intro hzero
    rw [hzero, Real.sqrt_zero] at hr
    exact lt_irrefl 0 hr
  have hinner : HasDerivAt (fun t => r0 ^ 2 + 2 * K * S * t) (2 * K * S) t :=
    (hasDerivAt_const_mul (2 * K * S)).const_add (r0 ^ 2)
  have h := hinner.sqrt harg
  have heq : 2 * K * S / (2 * Real.sqrt (r0 ^ 2 + 2 * K * S * t))
      = K * S / Real.sqrt (r0 ^ 2 + 2 * K * S * t) := by
    field_simp
  rwa [heq] at h

/-- No supersaturation (`S = 0`): for `r0 > 0` and any real `K, t`, the radius
stays `r0` (in the physical model `K >= 0`). -/
theorem no_supersaturation {r0 K t : ℝ} (hr0 : 0 < r0) :
    Real.sqrt (r0 ^ 2 + 2 * K * (0 : ℝ) * t) = r0 := by
  have harg : r0 ^ 2 + 2 * K * (0 : ℝ) * t = r0 ^ 2 := by ring
  rw [harg]
  exact Real.sqrt_sq (le_of_lt hr0)


end EarthScience
