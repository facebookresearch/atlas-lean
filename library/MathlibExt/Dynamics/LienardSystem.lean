/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PoincareBendixson

/-!
# The planar Liénard system

`lienardField f` is the vector field $(x, y) \mapsto (y - f(x), -x)$ on the Euclidean plane whose
autonomous equation is the planar Liénard system with linear restoring term, for any function
$f : \mathbb{R} \to \mathbb{R}$; the source defines the system for a continuously differentiable
$f$ with $f(0) = 0$.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*][teschl2012ode]
-/

@[expose] public section

namespace MathlibExt.Dynamics.LienardSystem

open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics

/-- **Planar Liénard system with linear restoring term.**
For a function $f : \mathbb{R} \to \mathbb{R}$, in the coordinates $(x, y)$ of the Euclidean plane
$\mathbb{R}^2$, the planar Liénard system is the autonomous equation
$$\dot x = y - f(x), \qquad \dot y = -x,$$
that is, $\dot p = F(p)$ for the vector field $F(x, y) = (y - f(x), -x)$ on $\mathbb{R}^2$; this
definition is $F$, for any $f$.

Source: introduced here, for any function $f$, as the vector field of the planar Liénard system of
[G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§7.2, (7.26),
p. 216)][teschl2012ode], which is defined there for a continuously differentiable $f$ with
$f(0) = 0$; the differentiability is the standing assumption of §6.2, p. 188, on the vector field
of an autonomous equation. -/
def lienardField (f : ℝ → ℝ) (p : Plane) : Plane :=
  !₂[p 1 - f (p 0), -p 0]

end MathlibExt.Dynamics.LienardSystem
