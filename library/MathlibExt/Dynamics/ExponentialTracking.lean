/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.StableUnstableManifolds
public import MathlibExt.Geometry.Manifold.IntegralCurve.Maximal
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Fixed-phase and whole-orbit exponential tracking sets

Let `U` be an open subset of `ℝⁿ = E n = EuclideanSpace ℝ (Fin n)` and let `f : ℝⁿ → ℝⁿ`. On `U`,
viewed as a manifold modelled on `ℝⁿ`, the map `x ↦ f x` is a vector field, with maximal flow
`Φ = maximalMFlow` and flow domain `maximalMFlowDomain`. For `x₀ ∈ U` let `q t = Φ (t, x₀)` and let
`Γ` be the set of its values. For `σ ∈ {1, -1}` (a unit of `ℤ`) and a phase `θ`:

* `fixedPhaseTrackingSet U f x₀ σ θ`, the fiber `M^σ_θ`: the points `x ∈ U` whose flow exists for
  all `t` with `σ t ≥ 0` and satisfies `sup_{σ t ≥ 0} e^{c |t|} ‖Φ (t, x) - q (t + θ)‖ < ∞` for some
  `c > 0`;
* `wholeOrbitTrackingSet U f x₀ σ T`, the set `M^σ(Γ)`: the union of the fibers over `0 ≤ θ < T`;
* `orbitApproachSet U f x₀ σ`, the set `W^σ(Γ)`: the points `x ∈ U` whose flow exists for all `t`
  with `σ t ≥ 0` and whose distance to `Γ` tends to `0` as `σ t → +∞`.

`fixedPhaseTrackingSet_add_period`: when `q` is `T`-periodic, the fiber depends only on the phase
modulo `T`.

## Implementation notes

The setting is meant for a smooth field `f` and a nonconstant periodic solution `q` of period
`T > 0`, but no definition here uses these assumptions, so none of them requires it; a theorem
that needs them assumes them. The space `ℝⁿ` is
`StableUnstableManifoldsProblem.E n`. The field `f` is a map on all of `ℝⁿ`, of which only the
values on `U` enter. A phase is a real number `θ`; the fiber of a phase modulo `T` is the fiber of
any of its representatives (`fixedPhaseTrackingSet_add_period`). The distance to `Γ` is
`Metric.infDist`, and "as `σ t → +∞`" is written with `t = σ s` and `s → +∞`. The planar predicate
`PlanarFlowStability.IsPeriodicOrbit` is not used: it is stated for fields on `ℝ × ℝ`, and the
definitions here do not need periodicity.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§12.3, pp. 320–321)
  (not read; unverified)][teschl2012ode]
-/

@[expose] public section

open Set Filter TopologicalSpace
open scoped Manifold Topology

noncomputable section

namespace MathlibExt.Dynamics

open StableUnstableManifoldsWanted.Dynamics.StableUnstableManifoldsProblem (E)

variable {n : ℕ}

/-- **Fixed-phase exponential tracking set.** Let $n \in \mathbb{N}$, let $U \subseteq \mathbb{R}^n$
be open and let $f : \mathbb{R}^n \to \mathbb{R}^n$. On $U$, viewed as a manifold modelled on
$\mathbb{R}^n$, the map $x \mapsto f(x)$ is a vector field; write $\Phi(t, x) \in U$ for its maximal
flow at $t \in \mathbb{R}$ and $x \in U$, defined for $(t, x)$ in the flow domain, with
$\Phi(t, x) = x$ by convention outside it. Let $x_0 \in U$ and $q(t) = \Phi(t, x_0)$ for
$t \in \mathbb{R}$. For $\sigma \in \{1, -1\}$ and $\theta \in \mathbb{R}$, the fiber
$M^\sigma_\theta$ is the set of $x \in U$ such that $(t, x)$ lies in the flow domain for every
$t \in \mathbb{R}$ with $\sigma t \ge 0$ and, for some $c > 0$,
$\sup_{\sigma t \ge 0} e^{c|t|}\,\|\Phi(t, x) - q(t + \theta)\| < \infty$. The definition requires
neither that $f$ be smooth nor that $q$ be a nonconstant periodic solution.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§12.3, pp. 320–321,
(12.16)–(12.17), (12.21) and (12.23)–(12.24)) (not read; unverified)][teschl2012ode]. -/
def fixedPhaseTrackingSet (U : Opens (E n)) (f : E n → E n) (x₀ : U) (σ : ℤˣ) (θ : ℝ) :
    Set (E n) :=
  {x | ∃ hx : x ∈ U,
    (∀ t : ℝ, 0 ≤ ((σ : ℤ) : ℝ) * t → (t, (⟨x, hx⟩ : U)) ∈ maximalMFlowDomain (I := 𝓘(ℝ, E n))
      (M := U) (fun y : U ↦ (f y : TangentSpace 𝓘(ℝ, E n) y))) ∧
    ∃ c > 0, BddAbove ((fun t : ℝ ↦ Real.exp (c * |t|) *
      ‖(maximalMFlow (I := 𝓘(ℝ, E n)) (M := U) (fun y : U ↦ (f y : TangentSpace 𝓘(ℝ, E n) y))
          (t, ⟨x, hx⟩) : E n) -
        (maximalMFlow (I := 𝓘(ℝ, E n)) (M := U) (fun y : U ↦ (f y : TangentSpace 𝓘(ℝ, E n) y))
          (t + θ, x₀) : E n)‖) '' {t | 0 ≤ ((σ : ℤ) : ℝ) * t})}

/-- **Whole-orbit exponential tracking set.** Let $n \in \mathbb{N}$, let $U \subseteq \mathbb{R}^n$
be open and let $f : \mathbb{R}^n \to \mathbb{R}^n$. On $U$, viewed as a manifold modelled on
$\mathbb{R}^n$, the map $x \mapsto f(x)$ is a vector field; write $\Phi(t, x) \in U$ for its maximal
flow at $t \in \mathbb{R}$ and $x \in U$, defined for $(t, x)$ in the flow domain, with
$\Phi(t, x) = x$ by convention outside it. Let $x_0 \in U$, let $q(t) = \Phi(t, x_0)$ for
$t \in \mathbb{R}$, and let $\Gamma$ be the orbit of $q$. For $\sigma \in \{1, -1\}$ and
$\theta \in \mathbb{R}$ let $M^\sigma_\theta$ be the set of $x \in U$ such that $(t, x)$ lies in
the flow domain for every $t$ with $\sigma t \ge 0$ and, for some $c > 0$,
$\sup_{\sigma t \ge 0} e^{c|t|}\,\|\Phi(t, x) - q(t + \theta)\| < \infty$. For $T \in \mathbb{R}$,
the whole-orbit set is $M^\sigma(\Gamma) = \bigcup_{0 \le \theta < T} M^\sigma_\theta$. The
definition requires neither that $f$ be smooth nor that $q$ be a nonconstant periodic solution of
period $T > 0$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§12.3, pp. 320–321,
(12.16)–(12.17), (12.21) and (12.23)–(12.24)) (not read; unverified)][teschl2012ode]. -/
def wholeOrbitTrackingSet (U : Opens (E n)) (f : E n → E n) (x₀ : U) (σ : ℤˣ) (T : ℝ) :
    Set (E n) :=
  ⋃ θ ∈ Ico 0 T, fixedPhaseTrackingSet U f x₀ σ θ

/-- **Points whose trajectory approaches the orbit.** Let $n \in \mathbb{N}$, let
$U \subseteq \mathbb{R}^n$ be open and let $f : \mathbb{R}^n \to \mathbb{R}^n$. On $U$, viewed as a
manifold modelled on $\mathbb{R}^n$, the map $x \mapsto f(x)$ is a vector field; write
$\Phi(t, x) \in U$ for its maximal flow at $t \in \mathbb{R}$ and $x \in U$, defined for $(t, x)$ in
the flow domain, with $\Phi(t, x) = x$ by convention outside it. Let $x_0 \in U$, let
$q(t) = \Phi(t, x_0)$ for $t \in \mathbb{R}$, and let $\Gamma = \{q(t) : t \in \mathbb{R}\}$. For
$\sigma \in \{1, -1\}$, the set $W^\sigma(\Gamma)$ consists of the $x \in U$ such that $(t, x)$ lies
in the flow domain for every $t \in \mathbb{R}$ with $\sigma t \ge 0$ and
$\inf_{z \in \Gamma} \|\Phi(t, x) - z\| \to 0$ as $\sigma t \to +\infty$, that is,
$\inf_{z \in \Gamma} \|\Phi(\sigma s, x) - z\| \to 0$ as $s \to +\infty$. The definition requires
neither that $f$ be smooth nor that $q$ be a nonconstant periodic solution.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§12.3, pp. 320–321,
(12.16)–(12.17), (12.21) and (12.23)–(12.24)) (not read; unverified)][teschl2012ode]. -/
def orbitApproachSet (U : Opens (E n)) (f : E n → E n) (x₀ : U) (σ : ℤˣ) : Set (E n) :=
  {x | ∃ hx : x ∈ U,
    (∀ t : ℝ, 0 ≤ ((σ : ℤ) : ℝ) * t → (t, (⟨x, hx⟩ : U)) ∈ maximalMFlowDomain (I := 𝓘(ℝ, E n))
      (M := U) (fun y : U ↦ (f y : TangentSpace 𝓘(ℝ, E n) y))) ∧
    Tendsto (fun s : ℝ ↦ Metric.infDist
      (maximalMFlow (I := 𝓘(ℝ, E n)) (M := U) (fun y : U ↦ (f y : TangentSpace 𝓘(ℝ, E n) y))
        (((σ : ℤ) : ℝ) * s, ⟨x, hx⟩) : E n)
      (range fun t : ℝ ↦ (maximalMFlow (I := 𝓘(ℝ, E n)) (M := U)
        (fun y : U ↦ (f y : TangentSpace 𝓘(ℝ, E n) y)) (t, x₀) : E n))) atTop (𝓝 0)}

/-- **A fixed-phase tracking set depends on the phase modulo the period.** Let $n \in \mathbb{N}$,
let $U \subseteq \mathbb{R}^n$ be open, let $f : \mathbb{R}^n \to \mathbb{R}^n$, and write
$\Phi(t, x) \in U$ for the maximal flow of the vector field $x \mapsto f(x)$ on $U$, with
$\Phi(t, x) = x$ by convention outside the flow domain. Let $x_0 \in U$ and
$q(t) = \Phi(t, x_0)$, and let $T \in \mathbb{R}$ with $q(t + T) = q(t)$ for every
$t \in \mathbb{R}$. Then for $\sigma \in \{1, -1\}$ and $\theta \in \mathbb{R}$ the fibers
$M^\sigma_{\theta + T}$ and $M^\sigma_\theta$ are equal, where $M^\sigma_\theta$ is the set of
$x \in U$ such that $(t, x)$ lies in the flow domain for every $t$ with $\sigma t \ge 0$ and, for
some $c > 0$, $\sup_{\sigma t \ge 0} e^{c|t|}\,\|\Phi(t, x) - q(t + \theta)\| < \infty$.

Source: derived here. -/
theorem fixedPhaseTrackingSet_add_period {U : Opens (E n)} {f : E n → E n} {x₀ : U} {T : ℝ}
    (hq : ∀ t, maximalMFlow (I := 𝓘(ℝ, E n)) (M := U)
      (fun y : U ↦ (f y : TangentSpace 𝓘(ℝ, E n) y)) (t + T, x₀) =
        maximalMFlow (I := 𝓘(ℝ, E n)) (M := U) (fun y : U ↦ (f y : TangentSpace 𝓘(ℝ, E n) y))
          (t, x₀)) (σ : ℤˣ) (θ : ℝ) :
    fixedPhaseTrackingSet U f x₀ σ (θ + T) = fixedPhaseTrackingSet U f x₀ σ θ := by
  ext x
  simp only [fixedPhaseTrackingSet, mem_ofPred_eq, ← add_assoc, hq]

end MathlibExt.Dynamics
