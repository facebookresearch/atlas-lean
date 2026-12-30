/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Dirichlet boundary data in polar coordinates on the unit disc

A boundary datum on the unit circle is a function `g` of the angle `θ`, prescribing the value
`g θ` at the point `(cos θ, sin θ)`. A solution of the Dirichlet problem with datum `g` is a real
function on the plane that is continuous on the closed unit disc, harmonic in the open disc and
equal to `g θ` at `(cos θ, sin θ)`.

## Main definitions

* `MathlibExt.Analysis.Complex.SolvesUnitDiscDirichletProblem`: `U` solves the Dirichlet problem
  on the unit disc with boundary datum `g`.
* `MathlibExt.Analysis.Complex.polarExpression`: the polar expression `U (r cos θ, r sin θ)`.

## Implementation notes

The plane is `ℂ`, the point `(x, y)` being `x + y i`; the open unit disc is `Metric.ball 0 1` and
the closed one is its closure. Being continuous on the closed disc and harmonic in the open disc
is Mathlib's `InnerProductSpace.HarmonicContOnCl U (Metric.ball 0 1)`: harmonic means twice
continuously differentiable with vanishing Laplacian `U_xx + U_yy` near each point. The boundary
condition is asked for `-π < θ ≤ π`. The datum `g` is a real function of the angle; the problem
is posed for continuous `g` that repeats with period `2π`, and the definition uses neither.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§4.10.1, (4.26), p. 264;
  §4.10.2, pp. 265–266) (not read; unverified)][leblDiffyQsV611]
-/

@[expose] public section

open Real

namespace MathlibExt.Analysis.Complex

/-- **Dirichlet boundary data in polar coordinates on the unit disc.** Write $x = r\cos\theta$,
$y = r\sin\theta$, with $r \ge 0$ and $-\pi < \theta \le \pi$. A boundary datum $g$ on the unit
circle prescribes the value $g(\theta)$ at $(\cos\theta, \sin\theta)$; as a function of the angle
it repeats with period $2\pi$. The Dirichlet problem for continuous $g$ asks for a real function
$U$ continuous on the closed unit disc, satisfying $U_{xx} + U_{yy} = 0$ throughout its interior
and $U(\cos\theta, \sin\theta) = g(\theta)$ on the boundary. Its polar expression is
$u(r, \theta) = U(r\cos\theta, r\sin\theta)$; at $r = 0$ this denotes a single value independent of
angle. Here $U$ solves the problem: $U$ is continuous on the closed unit disc and harmonic in the
open disc, which includes the twice continuous differentiability that the equation presupposes,
and $U(\cos\theta, \sin\theta) = g(\theta)$ for $-\pi < \theta \le \pi$. The definition takes any
real function $g$ of the angle.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§4.10.1, (4.26),
p. 264; §4.10.2, pp. 265–266) (not read; unverified)][leblDiffyQsV611]. -/
def SolvesUnitDiscDirichletProblem (g : ℝ → ℝ) (U : ℂ → ℝ) : Prop :=
  InnerProductSpace.HarmonicContOnCl U (Metric.ball 0 1) ∧
    ∀ θ ∈ Set.Ioc (-π) π, U ⟨cos θ, sin θ⟩ = g θ

-- The polar expression `u r θ = U (r cos θ, r sin θ)` of a function `U` on the plane.
@[nolint docBlame]
noncomputable def polarExpression (U : ℂ → ℝ) (r θ : ℝ) : ℝ :=
  U ⟨r * cos θ, r * sin θ⟩

-- At `r = 0` the polar expression is the single value `U 0`, whatever the angle.
theorem polarExpression_zero (U : ℂ → ℝ) (θ : ℝ) : polarExpression U 0 θ = U 0 := by
  simp only [polarExpression, zero_mul]
  rfl

end MathlibExt.Analysis.Complex
