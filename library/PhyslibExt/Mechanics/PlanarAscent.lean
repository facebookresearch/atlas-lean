/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The tangential speed equation for planar ascent

## i. Overview

A rocket in planar flight over $[0, t_b]$ has mass $m$, speed $v$, thrust component $T$ along
the direction of motion, drag magnitude $D$ and flight-path angle $\gamma$, measured upwards from
the local horizontal, under a downward gravitational acceleration of constant magnitude $g$. Its
speed satisfies the tangential speed equation $m \dot v = T - D - m g \sin\gamma$ at the interior
times of $[0, t_b]$.

## ii. Key results

* `SatisfiesTangentialSpeedEquation`: the speed satisfies the tangential speed equation.

## iii. Table of contents

* A. The tangential speed equation

## iv. References

* [R. Noomen, *Flight and Orbital Mechanics*, AE2-104, lecture hours 25 and 26, “Launchers”
  (slides 39–40)][noomen2012launchers] (not read; unverified)
-/

@[expose] public section

namespace PhyslibExt.Mechanics.PlanarAscent

open Set

/-! ## A. The tangential speed equation -/

/-- **Tangential speed equation for planar ascent.** Let $t_b \ge 0$ and $g > 0$ be real
constants. Let $m, v, T, D, \gamma : [0, t_b] \to \mathbb R$ denote mass, speed, the component of
thrust in the direction of motion, drag magnitude and flight-path angle, respectively. The angle
is measured upwards from the local horizontal, and $g$ is the magnitude of the downward
gravitational acceleration. Assume $m(t) > 0$ and $D(t) \ge 0$ throughout $[0, t_b]$ as
conditions on the input data. For these data, $v$ satisfies the tangential speed equation when it
is continuous on $[0, t_b]$ and at every $t \in (0, t_b)$ the ordinary derivative $\dot v(t)$
exists and satisfies

$$
m(t) \dot v(t) = T(t) - D(t) - m(t) g \sin\gamma(t).
$$

No derivative is required at an endpoint. If $t_b = 0$, there is no interior point at which to
impose the equation.

Here $m, v, T, D, \gamma$ are real functions on $\mathbb R$ whose values outside $[0, t_b]$ play
no role. The page assumes $t_b \ge 0$, $g > 0$, $m > 0$ and $D \ge 0$; none of these is needed to
state the equation, so the definition allows arbitrary data.

Source: as defined on the repository page `graph/roadmap/Analysis/ordinary-differential-equations/`
`mechanical-and-engineering-models/rocket-ascent-losses/tangential-speed-equation.md`, which
credits [R. Noomen, *Flight and Orbital Mechanics*, AE2-104, lecture hours 25 and 26, “Launchers”
(slides 39–40)][noomen2012launchers] (not read; unverified). -/
def SatisfiesTangentialSpeedEquation (t_b g : ℝ) (m v T D γ : ℝ → ℝ) : Prop :=
  ContinuousOn v (Icc 0 t_b) ∧
    ∀ t ∈ Ioo 0 t_b,
      DifferentiableAt ℝ v t ∧ m t * deriv v t = T t - D t - m t * g * Real.sin (γ t)

end PhyslibExt.Mechanics.PlanarAscent
