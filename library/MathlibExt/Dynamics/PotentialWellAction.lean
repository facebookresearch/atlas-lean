/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The action variable of a periodic oscillation

A particle of unit mass moving in a potential has a position `q` and a momentum `p`; a curve in
its phase plane is a map `t ↦ (q t, p t)`. For a family `γ` of such curves indexed by the energy
`E`, the action variable `I(E)` is `(2π)⁻¹` times the integral of `p(t) q̇(t)` over one period of
`γ E`, the least positive one. Along a periodic orbit this is the momentum integral `∮ p dq` over
one circuit, written in time coordinates.

## Main definitions

* `MathlibExt.Dynamics.PotentialWellAction.actionVariable`: the action variable.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§8.4)][teschl2012ode]
-/

@[expose] public section

namespace MathlibExt.Dynamics.PotentialWellAction

open Real

/-- **Action variable of a periodic oscillation.** For a family `γ` of curves in the phase plane
indexed by the energy `E`, with `γ E t = (q t, p t)` the position and the momentum at time `t`, the
action variable at `E` is `I(E) = (2π)⁻¹ ∫₀ᵀ p(t) q̇(t) dt`, where `q̇` is the derivative of
`t ↦ q t` and `T` is the infimum of the positive periods of `γ E`, its least positive period when
it has one. Along a periodic orbit traversed once in time `T` in the direction of motion, this is
the momentum integral `(2π)⁻¹ ∮ p dq` over one full circuit, written in time coordinates.
Conventions: `T` is `0`, and so is the action, when `γ E` has no positive period or has
arbitrarily small ones; `q̇` is `0` where `q` is not differentiable; and the integral is `0` when
its integrand is not integrable on `[0, T]`.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§8.4, (8.70))][teschl2012ode], where it is defined, as `(2π)⁻¹ ∮ p dq` along `γ_E`, for the
periodic orbits `γ_E` around a local minimum of a potential `U`, one for each energy `E`, of the
system with Hamiltonian `H(p, q) = p²/2 + U(q)` for a particle of unit mass (§6.7, (6.52)–(6.53)),
whose vector field is continuously differentiable (§6.2). The time form, for every family of
curves, and the conventions above are this definition's. -/
noncomputable def actionVariable (γ : ℝ → ℝ → ℝ × ℝ) (E : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ t in (0 : ℝ)..sInf {T : ℝ | 0 < T ∧ Function.Periodic (γ E) T},
    (γ E t).2 * deriv (fun s => (γ E s).1) t

/-- **Action variable over the least period.** For a family $\gamma$ of curves in the phase plane
indexed by the energy $E$, with $\gamma(E, t) = (q(t), p(t))$, if $T$ is the least positive period
of $t \mapsto \gamma(E, t)$, then the action variable at $E$ is
$I(E) = (2\pi)^{-1} \int_0^T p(t)\, \dot q(t) \, dt$, where $\dot q$ is the derivative of
$t \mapsto q(t)$, with the conventions of `actionVariable` for $\dot q$ and for the integral.

Source: derived here from the definition of `actionVariable`. -/
theorem actionVariable_eq_of_isLeast {γ : ℝ → ℝ → ℝ × ℝ} {E T : ℝ}
    (hT : IsLeast {T : ℝ | 0 < T ∧ Function.Periodic (γ E) T} T) :
    actionVariable γ E =
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..T, (γ E t).2 * deriv (fun s => (γ E s).1) t := by
  rw [actionVariable, hT.csInf_eq]

end MathlibExt.Dynamics.PotentialWellAction
