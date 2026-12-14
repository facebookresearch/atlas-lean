/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The nonconvex minimum-fuel powered descent guidance problem

## i. Overview

A powered descent vehicle (or a rendezvous terminal burn) in a uniform gravitational field
`g ∈ ℝ³` over a fixed horizon `[0, tf]`: position `r`, velocity `v` and mass `m > 0`, with net
thrust `T` and constant mass-depletion rate `α > 0`. The **nonconvex minimum-fuel powered descent
guidance (PDG) problem** maximizes the final mass `m(tf)` (equivalently minimizes propellant
consumption `m₀ - m(tf)`) subject to the variable-mass translational dynamics, a nonconvex
lower-and-upper-bounded thrust annulus and thrust-pointing cone, glide-slope, speed and dry-mass
state constraints, and fixed boundary conditions.

All norms here are the Euclidean norm on `ℝ³`, written `Real.sqrt (x ⬝ᵥ x)` since the default
norm on `Fin 3 → ℝ` is the sup norm, not the Euclidean one. A trajectory's data (gravity, horizon,
thrust limits, pointing and glide-slope angles, speed and mass limits, boundary conditions) are
bundled in `ProblemData`; `IsValidData` collects the page's standing sign and range conditions on
that data.

Two sources together state the problem.
[Blackmore, Açıkmeşe and Scharf][blackmore2010minimumlandingerror] restate it as their Problem 1,
with the dynamics, thrust annulus, glide-slope cone, dry-mass floor and initial conditions as their
eqs. (2)-(6), (8)-(9); that problem optimizes over the final time `tf` as well as the thrust
history, and ends at rest (`v(tf) = 0`), so the fixed horizon and the general final velocity `vf`
here are introduced rather than taken from either source. [Carson, Açıkmeşe and
Blackmore][carson2011losslessconvexification] add the thrust-pointing cone and the maximum-speed
constraint to the same problem.

## ii. Key results

* `ProblemData`: the fifteen constants of the problem (gravity, horizon, mass-depletion rate,
  thrust bounds, pointing direction and half-angle, minimum glide-slope elevation, speed and
  dry-mass limits, and the five boundary vectors/scalars).
* `IsValidData`: the page's sign and range conditions on `ProblemData`.
* `IsSolution`: `(r, v, m)` solves the variable-mass translational dynamics on `[0, tf]` under
  thrust `T`, as the Carathéodory integral equation (valid for a merely measurable, integrable
  right-hand side, matching the page's "a.e. on `[0, tf]`").
* `IsAdmissibleTrajectory`: `IsSolution` together with the thrust annulus, thrust-pointing cone,
  glide-slope, speed and dry-mass constraints at every time of `[0, tf]`, and the boundary
  conditions.
* `IsOptimalSolution`: an admissible trajectory, for valid data, whose final mass is at least
  that of every other admissible trajectory for the same data.

## iii. Table of contents

- `ProblemData`, `IsValidData`
- `IsSolution`
- `IsAdmissibleTrajectory`
- `IsOptimalSolution`

## iv. References

[Blackmore, Açıkmeşe and Scharf, *Minimum-Landing-Error Powered-Descent Guidance for Mars Landing
Using Convex Optimization* (Journal of Guidance, Control, and Dynamics 33(4), 2010, §II, Problem
1)][blackmore2010minimumlandingerror].
[Carson, Açıkmeşe and Blackmore, *Lossless Convexification of Powered-Descent Guidance with
Non-Convex Thrust Bound and Pointing Constraints* (2011 American Control Conference,
§II)][carson2011losslessconvexification].
-/

@[expose] public section

open Set MeasureTheory
open scoped Matrix

namespace PhyslibExt.Mechanics.PoweredDescentGuidance

/-- **Problem data.** The problem's fifteen constants, bundled for convenience.

Source: introduced here; each constant is named on the page, but not bundled into one named
structure. -/
structure ProblemData where
  /-- The uniform gravitational field. -/
  g : Fin 3 → ℝ
  /-- The horizon (positive under `IsValidData`). -/
  tf : ℝ
  /-- The mass-depletion rate (positive under `IsValidData`). -/
  α : ℝ
  /-- The lower thrust-magnitude bound (positive and at most `ρ2` under `IsValidData`). -/
  ρ1 : ℝ
  /-- The upper thrust-magnitude bound. -/
  ρ2 : ℝ
  /-- The thrust-pointing direction (a unit vector under `IsValidData`). -/
  nhat : Fin 3 → ℝ
  /-- The thrust-pointing half-angle (in `(0, π]` under `IsValidData`). -/
  θmax : ℝ
  /-- The minimum elevation `γgs` of the glide slope above horizontal. Under `IsValidData` it is in
  `(0, π/2)` and the cone has half-angle `π/2 - γgs` from the vertical. -/
  γgs : ℝ
  /-- The maximum speed (positive under `IsValidData`). -/
  vmax : ℝ
  /-- The dry-mass floor (positive and at most `m0` under `IsValidData`). -/
  mdry : ℝ
  /-- The initial mass. -/
  m0 : ℝ
  /-- The initial position. -/
  r0 : Fin 3 → ℝ
  /-- The initial velocity. -/
  v0 : Fin 3 → ℝ
  /-- The final position. -/
  rf : Fin 3 → ℝ
  /-- The final velocity. -/
  vf : Fin 3 → ℝ

/-- **Valid problem data.** The horizon is positive, the mass-depletion rate is positive, the
thrust bounds are positive and ordered, the pointing direction is a unit vector, the
thrust-pointing half-angle lies in `(0, π]`, the minimum elevation `γgs` of the glide slope above
horizontal lies in `(0, π/2)`, the speed bound is positive, and the dry-mass floor is positive and
at most the initial mass.

Source: [Blackmore, Açıkmeşe and Scharf (§II, Problem 1, eqs. (3) and
(5))][blackmore2010minimumlandingerror] and [Carson, Açıkmeşe and Blackmore (§II: ‖n̂‖ = 1 and
0 ≤ θ ≤ π in the pointing constraint, γgs ∈ (0, π/2) in eq. (4), m(tf) ≥ m0 − mf > 0 in eq. (8),
α > 0 below eq. (2))][carson2011losslessconvexification]; `tf > 0` and the exclusion of `θmax = 0`
are introduced here. -/
def IsValidData (data : ProblemData) : Prop :=
  0 < data.tf ∧ 0 < data.α ∧ 0 < data.ρ1 ∧ data.ρ1 ≤ data.ρ2 ∧
    data.nhat ⬝ᵥ data.nhat = 1 ∧ 0 < data.θmax ∧ data.θmax ≤ Real.pi ∧
    0 < data.γgs ∧ data.γgs < Real.pi / 2 ∧ 0 < data.vmax ∧
    0 < data.mdry ∧ data.mdry ≤ data.m0

/-- **Variable-mass translational dynamics, as a Carathéodory integral equation.** `(r, v, m)`
solves `ṙ = v`, `v̇ = g + T/m`, `ṁ = -α ‖T‖₂` on `[0, tf]` from `(r0, v0, m0)` under thrust `T`:
the three right-hand sides are integrable on `[0, tf]`, and position, velocity and mass equal
their initial value plus the integral of their rate, for every `t ∈ [0, tf]`.

For `tf ≥ 0` and `α > 0` this is the integral form of the stated dynamics (division by zero as in
Lean). In general the fields require interval integrability of `v`, of the acceleration and of the
thrust norm between `0` and `tf`, and impose the equations only on `Icc 0 tf`, which is empty for
`tf < 0`.

Source: [Blackmore, Açıkmeşe and Scharf (§II, Problem 1, eq. (2) for the dynamics and eq. (6) for
the initial conditions)][blackmore2010minimumlandingerror], restated here as the equivalent
integral equation for absolutely continuous states, so that the thrust may be measurable with
integrable right-hand sides, matching the page's "a.e. on `[0, tf]`". -/
structure IsSolution (data : ProblemData) (r v : ℝ → Fin 3 → ℝ) (m : ℝ → ℝ)
    (T : ℝ → Fin 3 → ℝ) : Prop where
  integrable_v : IntervalIntegrable v volume 0 data.tf
  integrable_accel : IntervalIntegrable (fun s => data.g + (m s)⁻¹ • T s) volume 0 data.tf
  integrable_thrustNorm : IntervalIntegrable (fun s => Real.sqrt (T s ⬝ᵥ T s)) volume 0 data.tf
  r_eq : ∀ t ∈ Icc (0 : ℝ) data.tf, r t = data.r0 + ∫ s in (0 : ℝ)..t, v s
  v_eq : ∀ t ∈ Icc (0 : ℝ) data.tf,
    v t = data.v0 + ∫ s in (0 : ℝ)..t, (data.g + (m s)⁻¹ • T s)
  m_eq : ∀ t ∈ Icc (0 : ℝ) data.tf,
    m t = data.m0 - data.α * ∫ s in (0 : ℝ)..t, Real.sqrt (T s ⬝ᵥ T s)

/-- **Admissible trajectory.** `(r, v, m, T)` solves the translational dynamics
(`IsSolution`) and, at every time of `[0, tf]`: the thrust magnitude lies within the
thrust bounds `[ρ1, ρ2]`; the thrust-pointing cone `nhat ⬝ T ≥ ‖T‖₂ cos θmax` holds; the
glide-slope cone `‖E (r - rf)‖₂ ≤ cᵀ (r - rf)` holds, with the vertical axis `e₁` (coordinate `0`),
horizontal projection `E` onto coordinates `1, 2`, and slope vector `c = e₁ / tan γgs`; the speed is
at most `vmax`; and the mass is at least `mdry`. For `IsValidData`, the allowed thrust shell is
nonconvex and `γgs` is the minimum elevation above horizontal, the glide-slope cone having
half-angle `π/2 - γgs` from the vertical. `IsAdmissibleTrajectory` takes the final conditions
`r(tf) = rf` and `v(tf) = vf` as explicit hypotheses; for `0 ≤ tf` the initial conditions
`r(0) = r0`, `v(0) = v0`, `m(0) = m0` then follow from `IsSolution`'s integral equations at
`t = 0`, but nothing here assumes `0 ≤ tf`.

Source: [Blackmore, Açıkmeşe and Scharf (§II, Problem 1, eq. (3) for the thrust annulus, eq. (4)
and (8)-(9) for the glide-slope cone, eq. (5) for the dry-mass floor, and eq. (6) for the initial
conditions)][blackmore2010minimumlandingerror] and [Carson, Açıkmeşe and Blackmore (§II, the
thrust-pointing cone and the maximum-speed
constraint)][carson2011losslessconvexification]; the final conditions `r(tf) = rf`, `v(tf) = vf`
generalize both sources' fixed target and rest-at-arrival (`v(tf) = 0`). -/
structure IsAdmissibleTrajectory (data : ProblemData) (r v : ℝ → Fin 3 → ℝ) (m : ℝ → ℝ)
    (T : ℝ → Fin 3 → ℝ) : Prop where
  isSolution : IsSolution data r v m T
  thrust_lower : ∀ t ∈ Icc (0 : ℝ) data.tf, data.ρ1 ≤ Real.sqrt (T t ⬝ᵥ T t)
  thrust_upper : ∀ t ∈ Icc (0 : ℝ) data.tf, Real.sqrt (T t ⬝ᵥ T t) ≤ data.ρ2
  pointing : ∀ t ∈ Icc (0 : ℝ) data.tf,
    Real.sqrt (T t ⬝ᵥ T t) * Real.cos data.θmax ≤ data.nhat ⬝ᵥ T t
  glideSlope : ∀ t ∈ Icc (0 : ℝ) data.tf,
    Real.sqrt ((r t - data.rf) 1 ^ 2 + (r t - data.rf) 2 ^ 2) ≤
      (r t - data.rf) 0 / Real.tan data.γgs
  speedBound : ∀ t ∈ Icc (0 : ℝ) data.tf, Real.sqrt (v t ⬝ᵥ v t) ≤ data.vmax
  dryMassFloor : ∀ t ∈ Icc (0 : ℝ) data.tf, data.mdry ≤ m t
  final_r : r data.tf = data.rf
  final_v : v data.tf = data.vf

/-- **The nonconvex minimum-fuel powered descent guidance problem.** `(r, v, m, T)` is an optimal
solution for valid data: it is admissible, and no admissible trajectory for the same data reaches
a strictly greater final mass. Maximizing `m(tf)` is equivalent to minimizing the propellant
consumption `m0 - m(tf)`, since `m0` is fixed by the data.

Source: [Blackmore, Açıkmeşe and Scharf (§II, Problem 1, eq.
(1))][blackmore2010minimumlandingerror], which also optimizes over the final time; the fixed
horizon `tf` is introduced here. -/
def IsOptimalSolution (data : ProblemData) (r v : ℝ → Fin 3 → ℝ) (m : ℝ → ℝ)
    (T : ℝ → Fin 3 → ℝ) : Prop :=
  IsValidData data ∧ IsAdmissibleTrajectory data r v m T ∧
    ∀ r' v' m' T', IsAdmissibleTrajectory data r' v' m' T' → m' data.tf ≤ m data.tf

end PhyslibExt.Mechanics.PoweredDescentGuidance
