/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PoincareBendixson
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Confocal parabolic coordinates in the plane

The parabolic coordinate map sends `(σ, τ)` to the point `(σ τ, (σ ^ 2 - τ ^ 2) / 2)` of the
Euclidean plane. For a fixed value of either parameter its level curve is a parabola with focus at
the origin, so the two families are confocal.

## Main definitions

* `MathlibExt.Analysis.PDE.parabolicCoordinateMap`: the parabolic coordinate map.

## Basic properties

* `dist_parabolicCoordinateMap_zero`: the point with parameters `(σ, τ)` lies at distance
  `(σ ^ 2 + τ ^ 2) / 2` from the origin.
* `abs_parabolicCoordinateMap_one_add_sq_right` and `abs_parabolicCoordinateMap_one_sub_sq_left`:
  that distance equals the distance to the line `y = -τ ^ 2`, the directrix of the parabola with
  fixed `τ`, and to the line `y = σ ^ 2`, the directrix of the parabola with fixed `σ`.

## Implementation notes

The plane is `MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics.Plane`, the Euclidean space
`EuclideanSpace ℝ (Fin 2)`, whose coordinates `v 0` and `v 1` are the two components of a vector
`v`. The map is defined by its formula at every `(σ, τ)`; it serves as a coordinate map on a local
patch away from `(σ, τ) = (0, 0)`. The distance from a point `v` to a horizontal line `y = c` is
`|v 1 - c|`.

## References

* [V. Ivrii, *Partial Differential Equations* (§6.3.4, (6.3.13), pp. 224–225)
  (not read; unverified)][ivrii2021pde]
-/

@[expose] public section

open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics (Plane)

namespace MathlibExt.Analysis.PDE

/-- **Confocal parabolic coordinates in the plane.** The parabolic coordinate map in the
Euclidean plane is

$$\Phi(\sigma, \tau) = \left(\sigma\tau, \tfrac12(\sigma^2 - \tau^2)\right).$$

For nonzero fixed values of either parameter, the level curves are confocal parabolas: each point
of such a parabola is equidistant from its focus and its directrix line, and the focus is common to
both families. The formula is used on a local coordinate patch away from $(\sigma, \tau) = (0, 0)$;
here it defines $\Phi$ at every $(\sigma, \tau) \in \mathbb R^2$.

Source: [V. Ivrii, *Partial Differential Equations* (§6.3.4, (6.3.13), pp. 224–225)
(not read; unverified)][ivrii2021pde]. -/
noncomputable def parabolicCoordinateMap (p : ℝ × ℝ) : Plane :=
  !₂[p.1 * p.2, (p.1 ^ 2 - p.2 ^ 2) / 2]

-- The two coordinates of the parabolic coordinate map.
@[simp]
theorem parabolicCoordinateMap_zero (σ τ : ℝ) : parabolicCoordinateMap (σ, τ) 0 = σ * τ := by
  simp [parabolicCoordinateMap]

@[simp]
theorem parabolicCoordinateMap_one (σ τ : ℝ) :
    parabolicCoordinateMap (σ, τ) 1 = (σ ^ 2 - τ ^ 2) / 2 := by
  simp [parabolicCoordinateMap]

-- The point with parameters `(σ, τ)` lies at distance `(σ ^ 2 + τ ^ 2) / 2` from the origin, the
-- common focus.
theorem dist_parabolicCoordinateMap_zero (σ τ : ℝ) :
    dist (parabolicCoordinateMap (σ, τ)) 0 = (σ ^ 2 + τ ^ 2) / 2 := by
  rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two, parabolicCoordinateMap_zero,
    parabolicCoordinateMap_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  rw [show (σ * τ) ^ 2 + ((σ ^ 2 - τ ^ 2) / 2) ^ 2 = ((σ ^ 2 + τ ^ 2) / 2) ^ 2 by ring]
  exact Real.sqrt_sq (by positivity)

-- With `τ` fixed, the point is as far from the focus as from the directrix `y = -τ ^ 2`.
theorem abs_parabolicCoordinateMap_one_add_sq_right (σ τ : ℝ) :
    |parabolicCoordinateMap (σ, τ) 1 - -τ ^ 2| = dist (parabolicCoordinateMap (σ, τ)) 0 := by
  rw [dist_parabolicCoordinateMap_zero, parabolicCoordinateMap_one,
    show (σ ^ 2 - τ ^ 2) / 2 - -τ ^ 2 = (σ ^ 2 + τ ^ 2) / 2 by ring]
  exact abs_of_nonneg (by positivity)

-- With `σ` fixed, the point is as far from the focus as from the directrix `y = σ ^ 2`.
theorem abs_parabolicCoordinateMap_one_sub_sq_left (σ τ : ℝ) :
    |parabolicCoordinateMap (σ, τ) 1 - σ ^ 2| = dist (parabolicCoordinateMap (σ, τ)) 0 := by
  rw [dist_parabolicCoordinateMap_zero, parabolicCoordinateMap_one,
    show (σ ^ 2 - τ ^ 2) / 2 - σ ^ 2 = -((σ ^ 2 + τ ^ 2) / 2) by ring, abs_neg]
  exact abs_of_nonneg (by positivity)

end MathlibExt.Analysis.PDE
