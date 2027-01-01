/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import MathlibExt.Analysis.SobolevMorrey

import Mathlib.Data.Fin.VecNotation

/-! # The Lorenz system with positive parameters -/

@[expose] public section

namespace MathlibExt.Analysis.ODE.Lorenz

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

/-- For real parameters $\sigma,r,b>0$, the autonomous Lorenz vector field sends the point
$(x,y,z)$ of Euclidean $\mathbb{R}^3$ to $(\sigma(y-x),rx-y-xz,xy-bz)$. Coordinates are in the
order $x,y,z$. The positivity hypotheses specify the parameter range, not the arithmetic.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§8.2, p. 234, (8.13) and the sentence immediately after it)][teschl2012ode] for the three
components and strict positivity; [the same book (§8.2, p. 236, paragraph following
(8.26))][teschl2012ode] for the phase space $\mathbb{R}^3$. Derived here: the first component
is written as $\sigma(y-x)$ instead of $-\sigma(x-y)$. -/
noncomputable def vectorField (σ r b : ℝ) (_hσ : 0 < σ) (_hr : 0 < r) (_hb : 0 < b)
    (u : E 3) : E 3 :=
  let (x, y, z) := (u 0, u 1, u 2)
  WithLp.toLp 2 ![σ * (y - x), r * x - y - x * z, x * y - b * z]

/-- **Lorenz system with positive parameters.** For real constants $\sigma,r,b>0$, the equations
hold for a curve $u:\mathbb{R}\to\mathbb{R}^3$ at a real time $t$ exactly when its Fréchet
derivative at $t$ is the continuous linear map $a\mapsto a\, (\sigma(y-x),rx-y-xz,xy-bz)$,
where $(x,y,z)=u(t)$ in that coordinate order. The right-hand side has no explicit time dependence.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§8.2, p. 234, (8.13) and the sentence immediately after it)][teschl2012ode] for the three
rate equations, their autonomy and the positivity of the parameters; [the same book (§8.2,
p. 236, paragraph following (8.26))][teschl2012ode] for the phase space $\mathbb{R}^3$.
Derived here: the Fréchet-derivative formulation of the three time derivatives and the
rewrite of $-\sigma(x-y)$ as $\sigma(y-x)$. -/
def SatisfiesAt (σ r b : ℝ) (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b)
    (u : ℝ → E 3) (t : ℝ) : Prop :=
  HasFDerivAt u (ContinuousLinearMap.toSpanSingleton ℝ (vectorField σ r b hσ hr hb (u t))) t

end MathlibExt.Analysis.ODE.Lorenz
