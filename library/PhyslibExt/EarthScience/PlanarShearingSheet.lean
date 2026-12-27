/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Calculus.HigherPartials
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Planar incompressible shearing sheet

A local patch of a disk rotates with a reference orbit.

## i. Overview

The radial tidal force balances the Coriolis force of the background shear. Taking the full
velocity as the unknown puts the same velocity in the acceleration and transport terms.

## ii. Key results

- `EarthScience.IsPlanarShearingSheet` gives the two momentum equations and incompressibility.

## iii. Table of contents

- A. Total velocity in the rotating plane

## iv. References

- [H. N. Latter and J. Papaloizou, *Local models of astrophysical discs*
  (arXiv:1708.09285v1, 2017, §§2.3, 3.1 and 3.3, pp. 3–5)][latterPapaloizou2017localv1].
- [P. J. Armitage, *Lecture notes on accretion disk physics*
  (arXiv:2201.07262v1, 2022, §II.C, p. 4)][armitage2022diskv1].
- [G. I. Ogilvie, *Astrophysical fluid dynamics*
  (arXiv:1604.03835v1, 2016, §2.2, p. 5)][ogilvie2016afdv1].

## A. Total velocity in the rotating plane
-/

namespace EarthScience

open MetaMathlibExt

/-- **Planar incompressible shearing sheet.** A Cartesian frame rotates at constant angular
speed `Ω > 0`. Coordinates `0, 1, 2` are outward radial offset `x`, distance `y` in the direction
of orbital motion and time `t`. At the reference orbit `q` is the negative logarithmic slope of
angular velocity with respect to radius. Write `S = q Ω`. Keplerian rotation gives `q = 3/2`.

The inviscid fluid has constant density and no vertical motion, vertical shear or height
dependence. The total velocity `(u,v)` includes the background `(0, -S x)`. Both components
and the pressure per unit density `p` are jointly C¹ on the plane over the open time interval
`J`. At every point there, with `D = ∂_t + u ∂_x + v ∂_y`, the equations are
`D u - 2 Ω v = 2 Ω S x - ∂_x p`, `D v + 2 Ω u = -∂_y p` and `∂_x u + ∂_y v = 0`.

Source: [H. N. Latter and J. Papaloizou, *Local models of astrophysical discs*
(arXiv:1708.09285v1, 2017, §2.3, (16)–(17), p. 3, §3.1, (24)–(25), p. 4, and
§3.3, (34)–(36), p. 5, with `q_R = -q`, `q_Z = 0` and `p = P / ρ₀`)][latterPapaloizou2017localv1].
[P. J. Armitage, *Lecture notes on accretion disk physics*
(arXiv:2201.07262v1, 2022, §II.C, (17) and (22), p. 4)][armitage2022diskv1].
[G. I. Ogilvie, *Astrophysical fluid dynamics*
(arXiv:1604.03835v1, 2016, §2.2, (2.2), p. 5)][ogilvie2016afdv1]. -/
@[expose] public def IsPlanarShearingSheet (J : Set ℝ) (Ω q : ℝ)
    (u v p : (Fin 3 → ℝ) → ℝ) : Prop :=
  let S := q * Ω
  let region : Set (Fin 3 → ℝ) := {z | z 2 ∈ J}
  let D (f : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) :=
    partialDeriv f 2 z + u z * partialDeriv f 0 z + v z * partialDeriv f 1 z
  IsOpen J ∧ J.OrdConnected ∧ 0 < Ω ∧
    ContDiffOn ℝ 1 u region ∧ ContDiffOn ℝ 1 v region ∧ ContDiffOn ℝ 1 p region ∧
    ∀ z ∈ region, D u z - 2 * Ω * v z = 2 * Ω * S * z 0 - partialDeriv p 0 z ∧
      D v z + 2 * Ω * u z = -partialDeriv p 1 z ∧
      partialDeriv u 0 z + partialDeriv v 1 z = 0

end EarthScience
