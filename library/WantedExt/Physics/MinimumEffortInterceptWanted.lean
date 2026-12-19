/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Minimum-effort interception and proportional navigation -/

open Set Filter MeasureTheory
open scoped Topology

namespace WantedExt.Physics

/-- Relative transverse displacement with initial state `(y₀, v₀)` at time `t₀`, constant target
acceleration `aT`, and interceptor acceleration command `u`, in integral form:
`y(t) = y₀ + v₀ (t - t₀) + (1 / 2) aT (t - t₀)² - ∫_{[t₀, t]} (t - τ) u(τ) dτ`.
For `t ≥ t₀` this is the integral form of `y'' = aT - u` with `y(t₀) = y₀` and `y'(t₀) = v₀`. -/
@[expose]
public noncomputable def interceptDisplacement (t₀ y₀ v₀ aT : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  y₀ + v₀ * (t - t₀) + 1 / 2 * aT * (t - t₀) ^ 2 -
    ∫ τ in Icc t₀ t, (t - τ) * u τ

/-- Relative transverse velocity before interception, in integral form, for initial velocity `v₀`
at time `t₀`, constant target acceleration `aT`, and interceptor acceleration command `u`:
`v(t) = v₀ + aT (t - t₀) - ∫_{[t₀, t]} u(τ) dτ`.
For `t ≥ t₀` this is the integral form of `v' = aT - u` with `v(t₀) = v₀`. -/
@[expose]
public noncomputable def interceptVelocity (t₀ v₀ aT : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  v₀ + aT * (t - t₀) - ∫ τ in Icc t₀ t, u τ

/-- The miss if the interceptor applies no further acceleration from time `t`. -/
@[expose]
public noncomputable def interceptZeroEffortMiss (t₀ tf y₀ v₀ aT : ℝ)
    (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  interceptDisplacement t₀ y₀ v₀ aT u t +
    interceptVelocity t₀ v₀ aT u t * (tf - t) + 1 / 2 * aT * (tf - t) ^ 2

/-- Acceleration effort with terminal weight `1 / (tf - t) ^ (N - 3)` over the interval
`[t₀, tf]`: `(1 / 2) ∫_{[t₀, tf]} u(t)² / (tf - t) ^ (N - 3) dt`. -/
@[expose]
public noncomputable def interceptEffort (t₀ tf N : ℝ) (u : ℝ → ℝ) : ℝ :=
  1 / 2 * ∫ t in Icc t₀ tf, u t ^ 2 / (tf - t) ^ (N - 3)

/-- Measurable commands of finite weighted effort, with integrable terminal miss
and locally integrable acceleration before interception. -/
@[expose]
public def InterceptAdmissible (t₀ tf N : ℝ) (u : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc t₀ tf)) ∧
    IntegrableOn (fun t => u t ^ 2 / (tf - t) ^ (N - 3)) (Icc t₀ tf) ∧
    IntegrableOn (fun t => (tf - t) * u t) (Icc t₀ tf) ∧
    ∀ t ∈ Ico t₀ tf, IntegrableOn u (Icc t₀ t)

/-- In a planar engagement linearized about the initial line of sight, with constant target
acceleration and fixed nondegenerate horizon `t₀ < tf`, the minimum-effort zero-miss command
is proportional navigation with ratio three. Its unique representative up to almost-everywhere
equality is `3 * z₀ * (tf - t) / (tf - t₀) ^ 3`; before interception its feedback form is
`3 * z(t) / (tf - t) ^ 2`, the ratio `z(t) / (tf - t) ^ 3` is constant, and both miss and
command tend to zero, with bounded command.

More generally, every `N > 0` gives the unique minimum of the weighted effort
`(1 / 2) * ∫ u(t)^2 / (tf - t)^(N - 3)` among zero-miss admissible commands. Its feedback
law is `N * z(t) / (tf - t)^2`, its error dynamics are `z' + N * z / (tf - t) = 0`, and
`z(t)` is proportional to `(tf - t)^N`. For `N > 3`, the terminal weight diverges and the
command tends to zero. The `N = 3` specialization is exactly the ordinary square-integrable
admissible class and unweighted effort.

Integral trajectories accommodate measurable commands. Weighted admissibility requires finite
weighted square integral, integrable terminal miss, and local integrability before `tf`;
it does not impose ordinary square integrability for arbitrary positive `N`. Uniqueness is
almost everywhere, and feedback and differential equations are asserted only before `tf`.

Source: S. He and C.-H. Lee, "Optimality of error dynamics in missile guidance problems",
Journal of Guidance, Control, and Dynamics 41(7), 1624–1633 (2018), Section IV.A,
equations (35)–(39). -/
public theorem_wanted minimumEffort_intercept_proportionalNavigation
    (t₀ tf y₀ v₀ aT N : ℝ) (horizon : t₀ < tf) (hN : 0 < N) :
    let z₀ := y₀ + v₀ * (tf - t₀) + 1 / 2 * aT * (tf - t₀) ^ 2
    let uN : ℝ → ℝ := fun t => N * z₀ * (tf - t) ^ (N - 2) / (tf - t₀) ^ N
    let y : (ℝ → ℝ) → ℝ → ℝ := interceptDisplacement t₀ y₀ v₀ aT
    let v : ℝ → ℝ := interceptVelocity t₀ v₀ aT uN
    let z : ℝ → ℝ := interceptZeroEffortMiss t₀ tf y₀ v₀ aT uN
    let J : (ℝ → ℝ) → ℝ := interceptEffort t₀ tf N
    InterceptAdmissible t₀ tf N uN ∧
    y uN tf = 0 ∧
    (∀ u : ℝ → ℝ, InterceptAdmissible t₀ tf N u →
      (y u tf = 0 ↔ ∫ t in Icc t₀ tf, (tf - t) * u t = z₀)) ∧
    (∀ u : ℝ → ℝ, InterceptAdmissible t₀ tf N u → y u tf = 0 →
      J uN ≤ J u ∧ (J u = J uN ↔ u =ᵐ[volume.restrict (Icc t₀ tf)] uN)) ∧
    (∀ t ∈ Ioo t₀ tf,
      HasDerivAt (y uN) (v t) t ∧ HasDerivAt v (aT - uN t) t ∧
        HasDerivAt z (-(tf - t) * uN t) t ∧
        HasDerivAt z (-N * z t / (tf - t)) t) ∧
    (∀ t ∈ Ico t₀ tf,
      uN t = N * z t / (tf - t) ^ (2 : ℕ) ∧
        z t = z₀ * ((tf - t) / (tf - t₀)) ^ N ∧
        z t / (tf - t) ^ N = z₀ / (tf - t₀) ^ N) ∧
    Tendsto z (𝓝[<] tf) (𝓝 0) ∧
    (N = 3 →
      (∀ u : ℝ → ℝ, InterceptAdmissible t₀ tf N u ↔
        MemLp u 2 (volume.restrict (Icc t₀ tf))) ∧
      (∀ u : ℝ → ℝ, J u = 1 / 2 * ∫ t in Icc t₀ tf, u t ^ 2) ∧
      (∀ t ∈ Icc t₀ tf, uN t = 3 * z₀ * (tf - t) / (tf - t₀) ^ (3 : ℕ)) ∧
      (∀ t ∈ Ico t₀ tf,
        uN t = 3 * z t / (tf - t) ^ (2 : ℕ) ∧
          z t / (tf - t) ^ (3 : ℕ) = z₀ / (tf - t₀) ^ (3 : ℕ)) ∧
      (∃ B : ℝ, ∀ t ∈ Icc t₀ tf, |uN t| ≤ B) ∧
      Tendsto uN (𝓝[<] tf) (𝓝 0)) ∧
    (3 < N →
      Tendsto (fun t : ℝ => 1 / (tf - t) ^ (N - 3)) (𝓝[<] tf) atTop ∧
        Tendsto uN (𝓝[<] tf) (𝓝 0))

end WantedExt.Physics
