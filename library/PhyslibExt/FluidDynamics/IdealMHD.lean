/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Physlib.FluidDynamics.FluidFlow.Kinematics
public import Physlib.FluidDynamics.FluidFlow.Momentum
public import Physlib.SpaceAndTime.Space.Derivatives.Curl

/-!
# Ideal magnetohydrodynamics of a perfect gas

A classical solution couples a compressible fluid to a magnetic field in Newtonian gravity.

## i. Overview

The SI model assumes perfect conduction and omits viscosity, heat exchange, dissipation,
displacement current and forces on net charge. On an open time interval and an open subset of
three-dimensional space, the density, velocity, pressure, temperature, gravitational potential
and magnetic induction are jointly `C¹`. Density, pressure and temperature are positive. The
heat-capacity ratio exceeds one, and the specific gas constant and vacuum permeability are
positive. The equations determine the electric field and current density but leave the
gravitational potential as input.

## ii. Key results

- `FluidDynamics.IsIdealMHDSolution` imposes the ideal MHD equations locally using the
  continuity residual, material acceleration and scalar material derivative of a `FluidFlow`.

## iii. Table of contents

- A. Classical solutions

## iv. References

- ATLAS, *Ideal MHD equations for a compressible gas* (Definition and its conventions).
-/

@[expose] public section

namespace FluidDynamics

open scoped Matrix

/-! ## A. Classical solutions -/

/-- A classical solution of Newtonian ideal MHD in SI units. The compressible perfect gas conducts
perfectly, with no viscosity, heat transfer or dissipation. There is no displacement current or
force from net electric charge. The constants are the heat-capacity ratio $\gamma>1$, specific gas
constant $R>0$ and vacuum permeability $\mu_0>0$.

On the product of an open time interval `I` and an open set `Ω` in three-dimensional space, the
flow's density $\rho$ and velocity $u$, pressure $p$, temperature $T$, prescribed gravitational
potential $\Phi$ and magnetic induction $B$ are jointly $C^1$, with $\rho,p,T>0$. There is no
field equation for $\Phi$. At each point the electric field is $E=-u\times B$ and the current
density is $J=\mu_0^{-1}\nabla\times B$. With spatial derivatives at fixed time and
$D_t=\partial_t+u\cdot\nabla$, the pointwise balances are
$\partial_t\rho+\nabla\cdot(\rho u)=0$, $\rho D_t u=-\nabla p-\rho\nabla\Phi+J\times B$,
$\partial_t B=\nabla\times(u\times B)$, $\nabla\cdot B=0$, $D_t p=-\gamma p\,\nabla\cdot u$
and $p=R\rho T$.

Source: ATLAS, *Ideal MHD equations for a compressible gas* (Definition, both displays and the
preceding field and parameter conventions). -/
def IsIdealMHDSolution (I : Set Time) (Ω : Set (Space 3)) (γ R μ₀ : ℝ) (flow : FluidFlow 3)
    (p T Φ : ScalarField 3) (B E J : VectorField 3) : Prop :=
  (IsOpen I ∧ I.OrdConnected ∧ IsOpen Ω) ∧
  (1 < γ ∧ 0 < R ∧ 0 < μ₀) ∧
  (ContDiffOn ℝ 1 (Function.uncurry flow.rho) (I ×ˢ Ω) ∧
    ContDiffOn ℝ 1 (Function.uncurry flow.velocity) (I ×ˢ Ω) ∧
    ContDiffOn ℝ 1 (Function.uncurry p) (I ×ˢ Ω) ∧
    ContDiffOn ℝ 1 (Function.uncurry T) (I ×ˢ Ω) ∧
    ContDiffOn ℝ 1 (Function.uncurry Φ) (I ×ˢ Ω) ∧
    ContDiffOn ℝ 1 (Function.uncurry B) (I ×ˢ Ω)) ∧
  ∀ t ∈ I, ∀ x ∈ Ω,
    (0 < flow.rho t x ∧ 0 < p t x ∧ 0 < T t x) ∧
    (E t x = -(flow.velocity t x ⨯ₑ₃ B t x) ∧ J t x = μ₀⁻¹ • Space.curl (B t) x) ∧
    FluidFlow.continuityResidual 3 flow t x = 0 ∧
    flow.rho t x • FluidFlow.materialAcceleration 3 flow t x =
      -Space.grad (p t) x - flow.rho t x • Space.grad (Φ t) x + (J t x ⨯ₑ₃ B t x) ∧
    Time.deriv (B · x) t = Space.curl (fun y ↦ flow.velocity t y ⨯ₑ₃ B t y) x ∧
    Space.div (B t) x = 0 ∧
    FluidFlow.materialDerivative 3 flow p t x = -γ * p t x * Space.div (flow.velocity t) x ∧
    p t x = R * flow.rho t x * T t x

end FluidDynamics
