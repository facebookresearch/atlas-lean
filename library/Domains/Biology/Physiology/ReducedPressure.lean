/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Reduced pressure in a fixed fluid region

`Pressure.classical` specifies the pressure problem, not its solvability or an equivalence
with a velocity formulation.
-/

@[expose] public section

namespace Pressure

open Laplacian
open scoped Topology

local notation "Point" => EuclideanSpace ℝ (Fin 3)

/-- **Fixed-domain pressure model for fluid–structure coupling.** Let $\Omega$ be an open
region in $\mathbb R^3$, $\Sigma$ a subset of its boundary, and $\rho>0$ the constant fluid
density. The supplied normal $n(x)$ must have unit length at each boundary point $x$ and
point outward: locally $\Omega$ is the negative set of a function $r$ vanishing at $x$,
with derivative $v\mapsto c\,n(x)\cdot v$ there for some $c>0$. The defining function and
scale may depend on $x$; no global smoothness is imposed.

At every real time $t$, the pressure $p(t,\cdot)$ is continuous on $\overline\Omega$ and
$C^2$ on $\Omega$, where $-\Delta p=0$. The Laplacian is the sum of the three second spatial
partials. At each point $x$ of $\Sigma$, the displacement $d(\cdot,x)$ has velocity and
acceleration $a=\partial_t^2d(t,x)$. The pressure has a unique spatial Fréchet derivative $L$
within $\overline\Omega$ at $x$, and $L(n(x))=-\rho\,a\cdot n(x)$.

On $\partial\Omega\setminus\Sigma$ the pressure itself equals $-g(t,x)\cdot n(x)$ for the
prescribed traction $g$. Its tangential component is unrestricted. The fields are written
as total functions but only their restrictions to the indicated sets matter.

Source: The ATLAS page *Fixed-domain pressure model for fluid–structure coupling* specifies
this classical solution convention. It credits [Jean-Frédéric Gerbeau and Marina Vidrascu,
*A quasi-Newton algorithm based on a reduced model for fluid-structure interaction problems in
blood flows* (§2.1, pp. 632–633, normal and traction conventions, and §3.1, p. 635, pressure
problem (15))][gerbeau2003quasinewton] (not read; unverified). -/
def classical (Ω interface : Set Point) (n : Point → Point) (ρ : ℝ)
    (d g : ℝ → Point → Point) (p : ℝ → Point → ℝ) : Prop :=
  IsOpen Ω ∧ interface ⊆ frontier Ω ∧
  (∀ x ∈ frontier Ω, ‖n x‖ = 1 ∧ ∃ (r : Point → ℝ) (c : ℝ), 0 < c ∧ r x = 0 ∧
    HasFDerivAt r (c • innerSL ℝ (n x)) x ∧ (∀ᶠ y in 𝓝 x, y ∈ Ω ↔ r y < 0)) ∧
  0 < ρ ∧
  ∀ t : ℝ, ContinuousOn (p t) (closure Ω) ∧ ContDiffOn ℝ 2 (p t) Ω ∧
    (∀ x ∈ Ω, -Δ (p t) x = 0) ∧
    (∀ x ∈ interface, ∃ v a : Point, HasDerivAt (fun s => d s x) v t ∧
      HasDerivAt (deriv (fun s => d s x)) a t ∧
      ∃ L : Point →L[ℝ] ℝ, HasFDerivWithinAt (p t) L (closure Ω) x ∧
        (∀ M, HasFDerivWithinAt (p t) M (closure Ω) x → M = L) ∧
        L (n x) = -ρ * inner ℝ a (n x)) ∧
    ∀ x ∈ frontier Ω \ interface, p t x = -inner ℝ (g t x) (n x)

end Pressure
