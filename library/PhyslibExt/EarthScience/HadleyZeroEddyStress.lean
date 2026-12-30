/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Hadley overturning in the absence of eddy stress

In a steady zonal mean at a fixed pressure above the boundary layer, the horizontal divergence of
the eddy momentum flux in the zonal wind budget is
$S = \frac{1}{a\cos^2\varphi}\frac{\partial}{\partial\varphi}(\cos^2\varphi\,\overline{u'v'})$,
where an overbar is the average over a full circle of longitude and $u' = u - \bar u$,
$v' = v - \bar v$ are the departures of the zonal and meridional winds from their averages. With
the vertical momentum transport neglected, the reduced balance $(f + \bar\zeta)\bar v = S$ relates
$S$ to the mean meridional wind $\bar v$, the Coriolis parameter $f$ and the mean relative
vorticity $\bar\zeta$.

## i. Overview

If $S = 0$ at a latitude where the reduced balance holds, then the mean meridional wind $\bar v$
or the mean absolute vorticity $f + \bar\zeta$ vanishes there.

## ii. Key results

- `EarthScience.hadley_zero_eddy_stress`: if the reduced balance holds and $S = 0$, then
  $\bar v = 0$ or $f + \bar\zeta = 0$.

## iii. Table of contents

- A. Zero eddy stress

## iv. References

- I. M. Held and GFD/2000 Fellows, *The General Circulation of the Atmosphere*, Woods Hole
  Oceanographic Institution, 2000 proceedings, lecture 1, pp. 4–5; lecture 6, (35)–(37) and the
  zero-stress case following (37), pp. 30–31 (not read; unverified)
- T. Schneider, P. A. O'Gorman and X. J. Levine, *Water vapor and the dynamics of climate
  changes*, Reviews of Geophysics 48 (2010), RG3001, §3.2, paragraph 27, (10), pp. 8–9
  (not read; unverified)
-/

public section

open MeasureTheory Real
open scoped Topology

namespace EarthScience

/-! ### A. Zero eddy stress -/

/-- **Hadley overturning in the absence of eddy stress.** On a planet of radius $a > 0$, at the
latitude $\varphi$ with $-\pi/2 < \varphi < \pi/2$, let $u$ and $v$ be the zonal and meridional
wind components as functions of longitude and latitude (`u lon φ'` and `v lon φ'`), in a steady
state at a fixed pressure above the boundary layer. An overbar denotes the average over a full
circle of longitude (`avg`) and a prime the departure from it, and $\overline{u'v'}$ (`eddyFlux`)
is the average of $u'v'$ at each latitude. Assume that these averages exist at every latitude
near $\varphi$ and that $\cos^2\varphi\,\overline{u'v'}$ is differentiable in latitude at
$\varphi$, and let

$$
S = \frac{1}{a\cos^2\varphi}\frac{\partial}{\partial\varphi}
\left(\cos^2\varphi\,\overline{u'v'}\right)
$$

there, the horizontal divergence of the eddy momentum flux. Let $f$ be the Coriolis parameter and
$\bar\zeta$ (`ζbar`) the mean vertical component of relative vorticity. If the balance
$(f + \bar\zeta)\bar v = S$ holds and $S = 0$ at this latitude, then $\bar v = 0$ or
$f + \bar\zeta = 0$ there. The positivity of $a$, the range of $\varphi$ and the existence of the
averages and of the derivative are assumptions of the setting; the conclusion does not use them.

This is `mul_eq_zero` applied to the balance with $S = 0$.

Sources:
- I. M. Held and GFD/2000 Fellows, *The General Circulation of the Atmosphere*, Woods Hole
  Oceanographic Institution, 2000 proceedings, lecture 1, pp. 4–5; lecture 6, (35)–(37) and the
  zero-stress case following (37), pp. 30–31 (not read; unverified)
- T. Schneider, P. A. O'Gorman and X. J. Levine, *Water vapor and the dynamics of climate
  changes*, Reviews of Geophysics 48 (2010), RG3001, §3.2, paragraph 27, (10), pp. 8–9
  (not read; unverified) -/
theorem hadley_zero_eddy_stress (a φ f ζbar : ℝ) (u v : ℝ → ℝ → ℝ) :
    let avg : (ℝ → ℝ) → ℝ := fun g => (2 * π)⁻¹ * ∫ lon in (0)..(2 * π), g lon
    let eddyFlux : ℝ → ℝ := fun φ' =>
      avg fun lon => (u lon φ' - avg fun lon' => u lon' φ') *
        (v lon φ' - avg fun lon' => v lon' φ')
    let S := 1 / (a * cos φ ^ 2) * deriv (fun φ' => cos φ' ^ 2 * eddyFlux φ') φ
    ∀ (_ha : 0 < a) (_hφ₁ : -(π / 2) < φ) (_hφ₂ : φ < π / 2)
      (_hu : ∀ᶠ φ' in 𝓝 φ, IntervalIntegrable (fun lon => u lon φ') volume 0 (2 * π))
      (_hv : ∀ᶠ φ' in 𝓝 φ, IntervalIntegrable (fun lon => v lon φ') volume 0 (2 * π))
      (_huv : ∀ᶠ φ' in 𝓝 φ, IntervalIntegrable (fun lon => (u lon φ' - avg fun lon' => u lon' φ') *
        (v lon φ' - avg fun lon' => v lon' φ')) volume 0 (2 * π))
      (_hdiff : DifferentiableAt ℝ (fun φ' => cos φ' ^ 2 * eddyFlux φ') φ),
      (f + ζbar) * avg (fun lon => v lon φ) = S → S = 0 →
      avg (fun lon => v lon φ) = 0 ∨ f + ζbar = 0 := by
  intro avg eddyFlux S _ha _hφ₁ _hφ₂ _hu _hv _huv _hdiff hbal hS
  rw [hS] at hbal
  exact (mul_eq_zero.mp hbal).symm

end EarthScience
