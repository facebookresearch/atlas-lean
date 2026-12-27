/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Hadley cell edges from the 500 hPa streamfunction

Given the latitude of peak overturning in each cell, locate its first poleward zero
and measure the combined angular span.
-/

open MeasureTheory Real Set

namespace EarthScience

/-- **Hadley cell edges at 500 hPa.** Use north-positive latitude in radians from
$-\pi/2$ to $\pi/2$ and pressure increasing downward in pascals. Assume hydrostatic
balance $dp=-\rho g\,dz$ with height $z$ and air density $\rho$. The planetary radius
`a` and constant gravitational acceleration `g` are positive.

The caller supplies the northward wind `v` averaged over longitude and one year.
At each latitude it must be integrable in pressure from the model top
$0\le p_{\mathrm{top}}<50000$ to $50000$ Pa. The mass streamfunction `Ψ` in kg/s
equals this pressure integral times $2\pi a\cos\varphi/g$.

The caller chooses `northPeak ≥ 0` and `southPeak ≤ 0` at maxima of $|\Psi|$ in
the respective cells. The northern edge is the least zero strictly north of
`northPeak`. The southern edge is the greatest zero strictly south of `southPeak`.
Each zero must be attained. The poles are eligible and additional zeros are allowed.
The angular span in radians is `northEdge - southEdge`.

Sources:
- [I. M. Held and GFD/2000 Fellows, *The General Circulation of the Atmosphere*
(lecture 4, pp. 19–20)][held2000circulation] for the hydrostatic layer mass.
- [J. Lu, G. A. Vecchi and T. Reichler, *Expansion of the Hadley cell under global
warming* (§2, ¶¶6–7, pp. 1–2, and §4, ¶14, p. 3)][lu2007hadley] for the averaging,
model top, first zeros and span.
- [S. A. Hill, S. Bordoni, J. L. Mitchell and J. M. Lora, *Interpreting Seasonal and
Interannual Hadley Cell Descending Edge Migrations via the Cell-Mean Rossby Number*
(arXiv:2411.14544v2, §3b, (7), p. 3)][hill2025hadley] for the normalization with
zero top pressure. The edge criterion here follows Lu, Vecchi and Reichler. -/
@[expose] public def HadleyStreamfunctionEdges (a g pTop : ℝ)
    (v : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ) (northPeak southPeak northEdge southEdge span : ℝ) : Prop :=
  0 < a ∧ 0 < g ∧ 0 ≤ pTop ∧ pTop < 50000 ∧
    (∀ φ ∈ Icc (-(π / 2)) (π / 2),
      IntervalIntegrable (v φ) volume pTop 50000 ∧
      Ψ φ = 2 * π * a * cos φ / g * (∫ p in pTop..(50000 : ℝ), v φ p)) ∧
    0 ≤ northPeak ∧ southPeak ≤ 0 ∧
    IsLeast {φ | φ ∈ Ioc northPeak (π / 2) ∧ Ψ φ = 0} northEdge ∧
    IsGreatest {φ | φ ∈ Ico (-(π / 2)) southPeak ∧ Ψ φ = 0} southEdge ∧
    span = northEdge - southEdge

end EarthScience
