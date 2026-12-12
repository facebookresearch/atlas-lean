/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.CortexSTNGPe.LinearModes
public import MathlibExt.Dynamics.DelayEquilibriumStability
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Delay-induced Hopf bifurcation in the cortex–STN–GPe resonance model

Chen, Wang, Kang and Ghori study a rate model of the subthalamic nucleus (STN), the external
globus pallidus (GPe) and the excitatory and inhibitory cortical populations, with one
membrane time constant `τ` and one synaptic transmission delay `T`
(`Domains.Biology.Neuroscience.CortexSTNGPe.field`). At an equilibrium the delay `T` enters the
linearization through the characteristic function `Δ(λ, T) = det (characteristicMatrix …)`, which
factors into an STN–GPe loop and a cortical loop (`characteristic_det`). The source shows that
the equilibrium loses stability by a Hopf bifurcation at the smallest delay `T₀` for which `Δ`
has a purely imaginary root `± i ω₀`, under a transversality condition and a stability condition
at zero delay.

* `charFun`: the characteristic function `Δ(λ, T)` at an equilibrium.
* `criticalDelays`: the delays `T ≥ 0` at which `Δ(·, T)` has a root `i ω` with `ω > 0`.
* `IsDelaySolution`: a continuous path that solves the delay equation with delay `T`.
* `IsOrbitallyAsymptoticallyStable`, `IsOrbitallyStable`: stability of a periodic orbit of the
  delay equation, measured by the distance of the history segments to the orbit.
* `hopf_bifurcation`: a variant of the source's Hopf theorem.

## Reference

* Yuzhen Chen, Jiang Wang, Yanqiu Kang and Muhammad Bilal Ghori, *Emergence of beta oscillations
  of a resonance model for Parkinson's disease*, Computational and Mathematical Methods in
  Medicine (2020), Sections 2.1 and 2.2, <https://doi.org/10.1155/2020/8824760>.
-/

@[expose] public section

namespace WantedExt.Biology.CortexSTNGPeHopfWanted

open Domains.Biology.Neuroscience.CortexSTNGPe
open MathlibExt.Analysis.ODE.DelayInstability
open MathlibExt.Dynamics.DelayEquilibriumStability
open Set Filter Topology Complex

/-- The characteristic function `Δ(λ, T) = det (characteristicMatrix P x T λ)` of the
linearization at the rates `x`, for the exponent `λ` and the delay `T`. -/
noncomputable def charFun (P : Params) (x : Fin 4 → ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  (characteristicMatrix P x T z).det

/-- The critical delays: the delays `T ≥ 0` for which `Δ(·, T)` has a root `i ω` with `ω > 0`. -/
def criticalDelays (P : Params) (x : Fin 4 → ℝ) : Set ℝ :=
  {T | 0 ≤ T ∧ ∃ ω : ℝ, 0 < ω ∧ charFun P x T (I * ω) = 0}

/-- `y` is a solution of the delay equation (3) with delay `T ≥ 0`: a continuous path that solves
`τ y' = response (input y(t - T)) - y(t)` for `t ≥ 0`, with its history on `(-∞, 0]` as the
initial datum. -/
def IsDelaySolution (P : Params) (T : ℝ) (hT : 0 ≤ T) (y : ℝ → Fin 4 → ℝ) : Prop :=
  ∃ hy : Continuous y, IsSolution T (field P hT) ⟨y, hy⟩

/-- The set of history segments of the path `y` with delay `T`: its orbit in the space of
histories. -/
def orbit (T : ℝ) (y : C(ℝ, Fin 4 → ℝ)) : Set C(Icc (-T) 0, Fin 4 → ℝ) :=
  range fun s => segment T y s

/-- **Orbital stability.** The periodic path `y` of the delay equation with delay `T` is
orbitally stable: for every `ε > 0` there is `δ > 0` such that every solution whose initial
history segment is within `δ` of the orbit of `y` stays within `ε` of it for all `t ≥ 0`,
distances being measured by the supremum norm of the history segments. -/
def IsOrbitallyStable (P : Params) (T : ℝ) (hT : 0 ≤ T) (y : C(ℝ, Fin 4 → ℝ)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z : C(ℝ, Fin 4 → ℝ), IsSolution T (field P hT) z →
    Metric.infDist (segment T z 0) (orbit T y) < δ →
      ∀ t, 0 ≤ t → Metric.infDist (segment T z t) (orbit T y) < ε

/-- **Orbital asymptotic stability.** The periodic path `y` is orbitally stable and the distance
of the history segments to the orbit tends to `0` for every solution that starts close enough
to the orbit. -/
def IsOrbitallyAsymptoticallyStable (P : Params) (T : ℝ) (hT : 0 ≤ T)
    (y : C(ℝ, Fin 4 → ℝ)) : Prop :=
  IsOrbitallyStable P T hT y ∧ ∃ δ > 0, ∀ z : C(ℝ, Fin 4 → ℝ), IsSolution T (field P hT) z →
    Metric.infDist (segment T z 0) (orbit T y) < δ →
      Tendsto (fun t => Metric.infDist (segment T z t) (orbit T y)) atTop (𝓝 0)

/-- **The Hopf bifurcation of the cortex–STN–GPe resonance model.** Let `x` be an equilibrium of
the model (`IsEquilibrium`), and let `T₀` be the smallest delay at which `Δ(·, T₀)` has a root
`i ω₀` with `ω₀ > 0` (replacing the first-loop H1 by a condition on the full determinant, with `T₀`
the least element of `criticalDelays`), and
such that `± i ω₀` are the only purely imaginary roots of `Δ(·, T₀)` (the source's sentence before
Eq. (42): the other roots have strictly negative real parts; with H3 and the minimality of `T₀`
this is the condition `honly`). Assume the transversality condition H2,
`Re (dλ/dT)⁻¹ ≠ 0` at `λ = i ω₀`, where `dλ/dT = -(∂Δ/∂T) / (∂Δ/∂λ)`, and the
Routh–Hurwitz conditions H3 for the quartic `λ⁴ + d₃ λ³ + d₂ λ² + d₁ λ + d₀` that `Δ(·, 0)` is:
`dᵢ > 0`, `d₃ d₂ > d₁` and `d₃ d₂ d₁ > d₁² + d₃² d₀`. Then:

* for every delay `0 ≤ T < T₀` the equilibrium is locally asymptotically stable for the delay
  equation (`IsLocallyAsymptoticallyStable`); and
* the equation has a Hopf bifurcation at `T₀`: there are a constant `c₁` such that the following
  holds (the source's `c₁(0)` is the coefficient of the Poincaré normal form (48) on the
  two-dimensional center manifold, computed by its Eqs. (49)–(62); it is not defined here, and
  the branch fixes only the sign of `Re c₁`), a constant `C > 0`, and for every small `ε > 0`
  a delay `T(ε)`, a period `p(ε)` and a nonconstant `p(ε)`-periodic solution `y_ε` of the delay
  equation with delay `T(ε)`, of amplitude of order `ε`, with
  `T(ε) = T₀ + μ₂ ε² + O(ε³)`, `μ₂ = -Re c₁ / Re λ'(T₀)`, and
  `p(ε) = 2π / ω₀ · (1 + T₂ ε² + O(ε³))`, `T₂ = -(Im c₁ + μ₂ Im λ'(T₀)) / ω₀`, where
  `λ'(T₀) = dλ/dT`. The periodic solutions are orbitally asymptotically stable if
  `β₂ = 2 Re c₁ < 0` and not orbitally stable if `β₂ > 0`. The sign of `μ₂` fixes the direction
  of the bifurcation: supercritical if `μ₂ > 0`, subcritical if `μ₂ < 0`.

The hypothesis H3 uses the coefficients of the characteristic polynomial of
`-τ⁻¹ I + delayedMatrix`, that is of `Δ(·, 0)`, not the printed coefficients (25) of the source,
whose `d₂` and `d₀` misprint (see `zero_delay_det`).

Source: Chen et al., Computational and Mathematical Methods in Medicine (2020), Section 2.1
(the conditions H1–H3 and the stability up to `T₀`) and Section 2.2, Eqs. (48)–(49) and
(63)–(64) (the normal form and the coefficients `μ₂`, `T₂`, `β₂`). -/
theorem_wanted hopf_bifurcation (P : Params) {x : Fin 4 → ℝ} (hx : IsEquilibrium P x)
    {T₀ ω₀ : ℝ} (hT₀ : IsLeast (criticalDelays P x) T₀) (hω₀ : 0 < ω₀)
    (hroot : charFun P x T₀ (I * ω₀) = 0)
    (honly : ∀ ω : ℝ, 0 < ω → charFun P x T₀ (I * ω) = 0 → ω = ω₀)
    (H2 : (-(deriv (charFun P x T₀) (I * ω₀)) /
      (deriv (fun T : ℝ => charFun P x T (I * ω₀)) T₀)).re ≠ 0)
    (H3 : let M : Matrix (Fin 4) (Fin 4) ℝ := (-(P.tau⁻¹)) • 1 + delayedMatrix P x
      let d : ℕ → ℝ := fun i => M.charpoly.coeff i
      0 < d 0 ∧ 0 < d 1 ∧ 0 < d 2 ∧ 0 < d 3 ∧ d 1 < d 3 * d 2 ∧
        d 1 ^ 2 + d 3 ^ 2 * d 0 < d 3 * d 2 * d 1) :
    (∀ (T : ℝ) (hT : 0 ≤ T), T < T₀ →
      IsLocallyAsymptoticallyStable (IsDelaySolution P T hT) x) ∧
    ∃ (c₁ : ℂ) (C ε₀ : ℝ) (T : ℝ → ℝ) (p : ℝ → ℝ) (y : ℝ → C(ℝ, Fin 4 → ℝ)),
      0 < C ∧ 0 < ε₀ ∧
      let lam' : ℂ := -(deriv (fun T : ℝ => charFun P x T (I * ω₀)) T₀) /
        (deriv (charFun P x T₀) (I * ω₀))
      let μ₂ : ℝ := -c₁.re / lam'.re
      let T₂ : ℝ := -(c₁.im + μ₂ * lam'.im) / ω₀
      ∀ ε ∈ Ioo 0 ε₀, ∃ hT : 0 ≤ T ε,
        IsSolution (T ε) (field P hT) (y ε) ∧ 0 < p ε ∧ (∀ t, y ε (t + p ε) = y ε t) ∧
        (∃ s t, y ε s ≠ y ε t) ∧ (∀ t, ‖y ε t - x‖ ≤ C * ε) ∧ (∃ t, ε / C ≤ ‖y ε t - x‖) ∧
        |T ε - (T₀ + μ₂ * ε ^ 2)| ≤ C * ε ^ 3 ∧
        |p ε - 2 * Real.pi / ω₀ * (1 + T₂ * ε ^ 2)| ≤ C * ε ^ 3 ∧
        (2 * c₁.re < 0 → IsOrbitallyAsymptoticallyStable P (T ε) hT (y ε)) ∧
        (0 < 2 * c₁.re → ¬ IsOrbitallyStable P (T ε) hT (y ε))

end WantedExt.Biology.CortexSTNGPeHopfWanted
