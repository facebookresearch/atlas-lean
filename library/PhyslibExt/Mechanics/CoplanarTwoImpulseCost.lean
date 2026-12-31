/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibAlpha.ClassicalMechanics.OrbitalMechanics.Hohmann.Optimality.KeplerConservation
public import PhyslibExt.Mechanics.OrbitalPorts
import Mathlib.Tactic.Ring

/-!
# Two-impulse cost between coplanar circles

## i. Overview

A planar coast supplies both endpoint velocities. The smaller and larger circles supply
the velocities before departure and after arrival, respectively. Orient the plane so
that both circles turn counterclockwise.

## ii. Key results

- `OrbitalPorts.IsPlanarKeplerArc.twoImpulseCost` evaluates the physical velocity cost
  from the arc premises and its two radius conditions. Its specification identifies
  the result with the two spatial velocity changes.

## iii. Table of contents

- A. Cost of a coast between two circles

## iv. References

- [L. Xie, Y. Zhang and J. Xu, *Hohmann Transfer via Constrained Optimization*
  (arXiv:1712.01512v1, §II, pp. 3–5 and §III.A, pp. 9–10)][xie2018hohmann]
- [M. Avendaño, V. Martín-Molina, J. Martín-Morales and J. Ortigas-Galindo,
  *An algebraic approach to the minimum-cost multi-impulse orbit transfer problem*
  (arXiv:1508.02243v1, §§1–3, pp. 1–5)][avendano2016orbit]
- Physlib at `7d983883c51c3b2519026b9fff4a1d9d6bc44ad2` supplies `KeplerArc.endpoints`
  and `PhysicalEndpoints.cost` in `ClassicalMechanics.HohmannOptimality`.
-/

namespace OrbitalPorts.IsPlanarKeplerArc

open scoped Matrix
open ClassicalMechanics.HohmannOptimality

/-! ## A. Cost of a coast between two circles -/

/-- **Two-impulse cost between coplanar circles.** Let `μ > 0` and `0 < r₁ < r₂`.
A collision-free planar Kepler coast for `μ` runs from radius `r₁` at `t₀` to radius `r₂`
at `t₁ > t₀`. Both phases and the duration may vary. The derivatives at both ends are
those of the unforced coast.

In the common plane centered at the attracting body, take the same sense of rotation
on both circles. At `p = (x, y)` of radius `r`, their velocity in these coordinates is
`u(p) = √(μ/r) (-y/r, x/r)`. For coast velocity `v` and endpoints `p₀, p₁`, the cost
in velocity units is the sum of Euclidean lengths
`‖v(t₀) - u(p₀)‖ + ‖u(p₁) - v(t₁)‖`.
The two velocities in each difference have zero third component. The returned value
comes with a proof of this formula using `OrbitalPorts.impulseMagnitude`. The coast may
have positive, negative or zero angular momentum.

Sources:
- [L. Xie, Y. Zhang and J. Xu, *Hohmann Transfer via Constrained Optimization*
(arXiv:1712.01512v1, §II, pp. 3–5, (1)–(7) and §III.A, pp. 9–10, (31), (33)–(34))][xie2018hohmann]
for the planar velocity convention in §II and the dynamics and physical cost in §III.A.
- [M. Avendaño, V. Martín-Molina, J. Martín-Morales and J. Ortigas-Galindo,
*An algebraic approach to the minimum-cost multi-impulse orbit transfer problem*
(arXiv:1508.02243v1, §1, p. 1, §2, p. 3 and §3, pp. 4–5, (17)–(18))][avendano2016orbit]
for free time and phases and the planar case. Their rescaling `w = v / √μ` gives physical
cost `√μ f₁` for the objective following (18). Their restriction to nondegenerate ellipses
is unnecessary for the definition. -/
@[expose] public noncomputable def twoImpulseCost {μ t₀ t₁ r₁ r₂ : ℝ} {x y vx vy : ℝ → ℝ}
    (h : IsPlanarKeplerArc μ t₀ t₁ x y vx vy) (hr : r₁ < r₂)
    (h₀ : Real.sqrt (x t₀ ^ 2 + y t₀ ^ 2) = r₁)
    (h₁ : Real.sqrt (x t₁ ^ 2 + y t₁ ^ 2) = r₂) :
    {d : ℝ // d =
      impulseMagnitude ![-(Real.sqrt (μ / r₁) * y t₀ / r₁), Real.sqrt (μ / r₁) * x t₀ / r₁, 0]
        ![vx t₀, vy t₀, 0] +
      impulseMagnitude ![vx t₁, vy t₁, 0]
        ![-(Real.sqrt (μ / r₂) * y t₁ / r₂), Real.sqrt (μ / r₂) * x t₁ / r₂, 0]} := by
  let a : KeplerArc μ := {
    t₀ := t₀
    t₁ := t₁
    time_order := h.time_order
    x := x
    y := y
    vx := vx
    vy := vy
    radius_pos := h.radius_pos
    dx := h.dx
    dy := h.dy
    dvx := h.dvx
    dvy := h.dvy
  }
  let p : ClassicalMechanics.HohmannOptimality.Units := {
    mu := μ
    r₁ := r₁
    r₂ := r₂
    mu_pos := h.mu_pos
    r₁_pos := h₀ ▸ h.radius_pos t₀ a.left_mem
    outward := hr
  }
  refine ⟨(KeplerArc.endpoints p a h₀ h₁).cost, ?_⟩
  have jump (b c d e : ℝ) :
      impulseMagnitude ![b, c, 0] ![d, e, 0] = Real.sqrt ((d - b) ^ 2 + (e - c) ^ 2) := by
    unfold impulseMagnitude speedSq dotProduct
    rw [Fin.sum_univ_three]
    simp [pow_two]
  have hr₀ : (a.state t₀).radius = r₁ := h₀
  have hr₁ : (a.state t₁).radius = r₂ := h₁
  have hp₀ : 0 < (a.state t₀).radius := h.radius_pos t₀ a.left_mem
  have hp₁ : 0 < (a.state t₁).radius := h.radius_pos t₁ a.right_mem
  change Real.sqrt ((a.state t₀).radial ^ 2 + ((a.state t₀).tangent - p.speed) ^ 2) +
    Real.sqrt ((a.state t₁).radial ^ 2 + ((a.state t₁).tangent - p.circular₂) ^ 2) = _
  rw [← (a.state t₀).impulse_polar p.speed hp₀,
    ← (a.state t₁).impulse_polar p.circular₂ hp₁, p.circular₂_eq_sqrt]
  simp only [PlanarState.impulse, hr₀, hr₁, jump]
  dsimp only [KeplerArc.state, a, p, ClassicalMechanics.HohmannOptimality.Units.speed]
  apply congrArg₂ (· + ·)
  · apply congrArg Real.sqrt
    ring
  · apply congrArg Real.sqrt
    ring

end OrbitalPorts.IsPlanarKeplerArc
