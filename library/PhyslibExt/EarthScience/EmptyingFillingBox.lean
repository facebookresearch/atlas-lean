/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# Steady mixing efficiency of an emptying–filling box

## i. Overview

A dense plume descends from a point source of pure buoyancy. Ambient fluid enters at
the top of a box of height `H` and occupies the upper layer of depth `h`. The denser
mixed layer discharges through the bottom. The two-layer budget neglects the volume
of the plume.

In steady exchange, irreversible mixing replaces the background potential energy
removed by ventilation. The efficiency compares this replacement rate with the
power supplied by the buoyancy source.

## ii. Key results

The mixing efficiency equals the fraction `1 - h / H` of the box occupied by the
mixed layer.

## iii. Table of contents

- A. Steady buoyancy and energy balances

## iv. References

- [M. S. Davies Wykes, C. Hogg, J. Partridge and G. O. Hughes,
  *Energetics of mixing for the filling box and the emptying-filling box*,
  arXiv:1804.02933v2 (2018, Fig. 1 on p. 3, (4) on p. 4 and §3.1, (12)–(14)
  on p. 7)][davieswykes2018energetics].
-/

namespace EarthScience

/-! ## A. Steady buoyancy and energy balances -/

/-- **Mixing efficiency of a ventilated box in steady exchange.** A descending plume
from a point source of pure buoyancy feeds a lower layer of density `ρm`. The upper
ambient layer has density `ρa` and depth `h` in a box of height `H`. Neglect the plume
volume. Let `g` be gravitational acceleration, `ρ₀` the Boussinesq reference density,
`Q` the ventilation volume flow rate and `F₀` the magnitude of the source buoyancy flux.

Steady buoyancy balance gives `g (ρm - ρa) Q = ρ₀ F₀`. Mixing replenishes the power
`g (ρm - ρa) Q (H - h)` lost to ventilation. Relative to the sole power input `ρ₀ F₀ H`,
this gives the mixed-layer depth fraction. The hypotheses with an underscore retain
the physical conditions `0 < h < H`, `0 < ρa < ρm`, `g > 0` and `Q > 0`. Once balance
is given, only positivity of `ρ₀`, `F₀` and `H` is needed to justify cancellation.

Source: [M. S. Davies Wykes, C. Hogg, J. Partridge and G. O. Hughes,
*Energetics of mixing for the filling box and the emptying-filling box*,
arXiv:1804.02933v2 (2018, Fig. 1 on p. 3, (4) on p. 4 and §3.1, (12)–(14)
on p. 7)][davieswykes2018energetics]. -/
public theorem emptying_filling_box_mixing_efficiency {H h ρa ρm g ρ₀ Q F₀ : ℝ}
    (hH : 0 < H) (_hh : 0 < h) (_hhH : h < H) (_ha : 0 < ρa) (_hm : ρa < ρm)
    (_hg : 0 < g) (hρ : 0 < ρ₀) (_hQ : 0 < Q) (hF : 0 < F₀)
    (hbalance : g * (ρm - ρa) * Q = ρ₀ * F₀) :
    g * (ρm - ρa) * Q * (H - h) / (ρ₀ * F₀ * H) = 1 - h / H := by
  rw [hbalance, mul_div_mul_left _ _ (mul_pos hρ hF).ne', same_sub_div hH.ne']

end EarthScience
