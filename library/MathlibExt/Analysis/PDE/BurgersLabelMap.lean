/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.LineIsometry
public import MathlibExt.Analysis.PDE.ScalarConservationLaw

/-!
# The initial-label map of the inviscid Burgers equation

For the inviscid Burgers equation `u_t + u u_x = 0` on the line with initial velocity `g`, the
formal characteristic labelled by the initial position `a` is the straight line along which the
position at time `t` is `a + t * g a`. A classical `C¹` solution with initial data `g` on
`[0, T) × ℝ` keeps the value `g a` along this line for `0 ≤ t < T`.

## Main definitions

* `MathlibExt.Analysis.ScalarConservationLawWanted.burgersLabelMap`: the position `a + t * g a`
  that the formal characteristic labelled by `a` reaches at time `t`.

* `MathlibExt.Analysis.ScalarConservationLawWanted.burgersLabelLine`: the line labelled by `a`
  as a curve in time-space coordinates, with time first as in `spacetimePoint`.

## Basic properties

* `burgersLabelLine_time` and `burgersLabelLine_space`: the two coordinates of the labelled
  line.

## Implementation notes

The map is defined for every real time, since its formula needs no restriction; `t ≥ 0` is
forward time. The lines are formal characteristics: two of them can cross, as for the initial
velocity `g a = -a` at time `1`, and past a crossing no classical solution keeps the values `g a`
on both.

## References

* [V. Ivrii, *Partial Differential Equations* (§2.1.6, Example 2.1.7)][ivrii2021pde]
-/

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.InnerProductSpace.LineIsometry (lineIsometry)

@[expose] public section

namespace MathlibExt.Analysis.ScalarConservationLawWanted

/-- **Initial-label map for the inviscid Burgers equation.** Let $g : \mathbb R \to \mathbb R$ be
the velocity prescribed at time zero for the inviscid Burgers equation $u_t + u\,u_x = 0$ on the
line. The characteristic map at time $t$ sends the initial position $a$ to
$\Psi_t(a) = a + t\,g(a)$, the position at time $t$ on the formal characteristic that starts at
$a$. It is defined here for every real $t$; forward time is $t \ge 0$.

Source: [V. Ivrii, *Partial Differential Equations* (§2.1.6, Example 2.1.7, p. 31)][ivrii2021pde],
where the characteristic through the initial point $(y, 0)$ moves with the constant speed
$g(y)$. -/
def burgersLabelMap (g : ℝ → ℝ) (t a : ℝ) : ℝ :=
  a + t * g a

/-- **Line labelled by an initial position.** For the inviscid Burgers equation with initial
velocity $g$, the line labelled by the initial position $a$ is the curve
$t \mapsto (t, \Psi_t(a))$ in time-space coordinates, where $\Psi_t(a) = a + t\,g(a)$ is the
initial-label map; the curve lies in the plane $\mathbb R^2$ with the time coordinate first, and
it is parametrized by every real $t$.

Source: [V. Ivrii, *Partial Differential Equations* (§2.1.6, Example 2.1.7,
p. 31)][ivrii2021pde]. -/
noncomputable def burgersLabelLine (g : ℝ → ℝ) (a t : ℝ) : E 2 :=
  spacetimePoint (lineIsometry (burgersLabelMap g t a)) t

-- The time coordinate (slot `0`) of the labelled line at time `t` is `t`.
@[simp] theorem burgersLabelLine_time (g : ℝ → ℝ) (a t : ℝ) : burgersLabelLine g a t 0 = t := by
  simp [burgersLabelLine, spacetimePoint]

-- The space coordinate (slot `1`) of the labelled line at time `t` is `burgersLabelMap g t a`.
@[simp] theorem burgersLabelLine_space (g : ℝ → ℝ) (a t : ℝ) :
    burgersLabelLine g a t 1 = burgersLabelMap g t a := by
  simp [burgersLabelLine, spacetimePoint]

end MathlibExt.Analysis.ScalarConservationLawWanted
