/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Sign.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Module.Cardinality
import MathlibExt.Analysis.Complex.RectilinearCycle

/-!
# Formal hydrodynamic limit of reversing myxobacteria

The kinetic model follows the density `f x θ s t` of cells at position `x`, angle `θ`, age `s` and
time `t`. Cells glide in the direction `θ`, align with the local nematic axis, and can reverse only
at ages above the refractory period. `hydrodynamicLimit` identifies the limit of a family of
solutions under strong alignment. Given the limit passages of `IsFormalLimit`, the limit is a
two-population generalized von Mises equilibrium, and its masses and its axis solve the
age-structured hydrodynamic system. The source is cited in the docstring of that theorem.

## Outline of the proof

* **Equilibria.** The alignment term of the limit vanishes off the singular rays
  (`alignment_limit`). So the alignment flux is constant on each half-circle, and it is zero because
  it vanishes on the singular rays. The remaining first-order equation has only multiples of the
  angular weight as solutions (`eq_weight_of_alignment_eq_zero`). Continuity gives the ages `0` and
  `1` and the singular rays (`IsAligned.eq_equilibrium`).
* **Residual.** The axis moves in space and time, so the derivatives of the equilibrium also contain
  the logarithmic derivative of the weight, `-tilt` (`IsAligned.residual_arc`).
* **Moments.** The collision invariant `g` is bounded, odd and `π`-periodic. Parity and one
  integration by parts give the mass and the moment against `g` of each angular profile
  (`integral_profile`, `integral_g_profile`).
* **Equations.** The half-circle masses of the residual vanish, which gives the two mass equations
  (`IsAligned.mass_equation`). Its moment against `g`, integrated over the ages, vanishes too;
  differentiation under the age integral then gives the equation of the axis
  (`IsAligned.orientation_equation`). The condition at age zero gives the renewals
  (`IsAligned.renewal`).
-/

namespace WantedExt.Biology.ReversingMyxobacteriaWanted

open MeasureTheory Filter Topology Set

@[expose] public section

abbrev Position := ℝ × ℝ
abbrev Distribution := Position → ℝ → ℝ → ℝ → ℝ
abbrev Density := Position → ℝ → ℝ → ℝ
abbrev Direction := Position → ℝ → ℝ

/-- The unit gliding direction. -/
noncomputable def velocity (θ : ℝ) : Position := (Real.cos θ, Real.sin θ)

/-- The directional derivative in the plane. -/
noncomputable def along (u : Position → ℝ) (w x : Position) : ℝ :=
  w.1 * deriv (fun z => u (z, x.2)) x.1 + w.2 * deriv (fun z => u (x.1, z)) x.2

/-- Divergence in Cartesian coordinates. -/
noncomputable def divergence (u : Position → Position) (x : Position) : ℝ :=
  deriv (fun z => (u (z, x.2)).1) x.1 + deriv (fun z => (u (x.1, z)).2) x.2

/-- The reversal rate $\Lambda(\sigma, s)$: $\mathrm{rate}(\sigma)$ for age $s > 1$ and $0$ for
$s \le 1$; age is physical time since reversal divided by $T$. -/
noncomputable def reversalRate (rate : ℝ → ℝ) (σ s : ℝ) : ℝ :=
  if 1 < s then rate σ else 0

/-- The angular weight $w_d(\theta) = \exp(-1/(d\,|\cos\theta|))$ for $\cos\theta \ne 0$, and $0$
where $\cos\theta = 0$. -/
noncomputable def weight (d θ : ℝ) : ℝ :=
  if Real.cos θ = 0 then 0 else Real.exp (-1 / (d * |Real.cos θ|))

/-- The normalization $Z_d = \int_{-\pi/2}^{\pi/2} w_d(\theta)\,d\theta$. -/
noncomputable def normalization (d : ℝ) : ℝ :=
  ∫ θ in -(Real.pi / 2)..(Real.pi / 2), weight d θ

/-- The generalized von Mises distribution $M(\theta) = w_d(\theta - \theta_0)/Z_d$ of Lemma 2.1. -/
noncomputable def vonMises (d θ₀ θ : ℝ) : ℝ := weight d (θ - θ₀) / normalization d

/-- The first-quadrant integral defining the angular GCI: for $\theta$ in the first quadrant,
$g(\theta) = -\int_0^\theta N(\beta) / (\cos^2\beta\, \exp(-1/(d\cos\beta)))\,d\beta$, where
$N(\beta) = \int_\beta^{\pi/2} \sin 2\alpha\, \exp(-1/(d\cos\alpha))\,d\alpha$. -/
noncomputable def gQuadrant (d θ : ℝ) : ℝ :=
  -(∫ β in (0 : ℝ)..θ,
    (∫ α in β..(Real.pi / 2),
      Real.sin (2 * α) * Real.exp (-1 / (d * Real.cos α))) /
      (Real.cos β ^ 2 * Real.exp (-1 / (d * Real.cos β))))

/-- The odd, nematically periodic extension of the angular GCI. Values on the singular
rays are set to zero; its first-quadrant integral and all weighted averages are unaffected. -/
noncomputable def g (d θ : ℝ) : ℝ :=
  (SignType.sign (Real.cos θ) : ℝ) * (SignType.sign (Real.sin θ) : ℝ) *
    gQuadrant d (Real.arcsin |Real.sin θ|)

/-- Average over the first quadrant with respect to the generalized von Mises weight. -/
noncomputable def average (d : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..(Real.pi / 2), φ θ * weight d θ) /
    (∫ θ in (0 : ℝ)..(Real.pi / 2), weight d θ)

/-- The transport coefficient $d_1 = \langle\cos\theta\rangle$ of equation (2.16), the average of
$\cos\theta$ over the first quadrant with respect to the weight $w_d$. -/
noncomputable def d₁ (d : ℝ) : ℝ := average d Real.cos

/-- The orientation transport coefficient
$d_2 = \langle g \sin\theta/\cos\theta\rangle / \langle g \sin\theta/\cos^2\theta\rangle$ of
equation (2.16), with first-quadrant averages with respect to the weight $w_d$. -/
noncomputable def d₂ (d : ℝ) : ℝ :=
  average d (fun θ => gQuadrant d θ * Real.sin θ / Real.cos θ) /
    average d (fun θ => gQuadrant d θ * Real.sin θ / Real.cos θ ^ 2)

/-- The orientation pressure coefficient
$\mu = d\,\langle g\sin\theta\rangle / \langle g \sin\theta/\cos^2\theta\rangle$ of equation (2.16),
with first-quadrant averages with respect to the weight $w_d$. -/
noncomputable def μ (d : ℝ) : ℝ :=
  d * average d (fun θ => gQuadrant d θ * Real.sin θ) /
    average d (fun θ => gQuadrant d θ * Real.sin θ / Real.cos θ ^ 2)

/-- The positive (`a = 1`) or negative (`a = -1`) angular half-circle. -/
def halfCircle (a θ₀ : ℝ) : Set ℝ :=
  {θ | θ ∈ Ioc (-Real.pi) Real.pi ∧ 0 < a * Real.cos (θ - θ₀)}

/-- A half-circle mass at a fixed age. -/
noncomputable def angularMass (a : ℝ) (f : Distribution) (Θ : Direction)
    (x : Position) (s t : ℝ) : ℝ := ∫ θ in halfCircle a (Θ x t), f x θ s t

/-- The local mass of one of the counter-moving populations. -/
noncomputable def kineticMass (a : ℝ) (f : Distribution) (Θ : Direction)
    (x : Position) (t : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), angularMass a f Θ x s t

/-- Nematic current, integrated over age and one full angular period. -/
noncomputable def nematicCurrent (f : Distribution) (x : Position) (t : ℝ) : Position :=
  (∫ s in Ioi (0 : ℝ), ∫ θ in (-Real.pi)..Real.pi, Real.cos (2 * θ) * f x θ s t,
   ∫ s in Ioi (0 : ℝ), ∫ θ in (-Real.pi)..Real.pi, Real.sin (2 * θ) * f x θ s t)

/-- A real local lift of the nematic mean axis, defined by the nonzero current.
Adding `π` gives the same axis and exchanges the labels of its two populations. -/
def IsNematicDirection (f : Distribution) (Θ : Direction) : Prop :=
  ∀ x t, 0 < t →
    let J := nematicCurrent f x t
    let r := Real.sqrt (J.1 ^ 2 + J.2 ^ 2)
    0 < r ∧ r * Real.cos (2 * Θ x t) = J.1 ∧ r * Real.sin (2 * Θ x t) = J.2

/-- The angular alignment flux
$\varsigma \sin(\theta - \Theta)\, f + d\cos^2(\theta - \Theta)\,\partial_\theta f$ with
$\varsigma = \operatorname{sign}\cos(\theta - \Theta)$, the bracket of equation (2.10). -/
noncomputable def alignmentFlux (d : ℝ) (f : Distribution) (Θ : Direction)
    (x : Position) (θ s t : ℝ) : ℝ :=
  (SignType.sign (Real.cos (θ - Θ x t)) : ℝ) * Real.sin (θ - Θ x t) * f x θ s t +
    d * Real.cos (θ - Θ x t) ^ 2 * deriv (fun α => f x α s t) θ

/-- The alignment collision operator: the $\theta$-derivative of the angular alignment flux. -/
noncomputable def alignment (d : ℝ) (f : Distribution) (Θ : Direction)
    (x : Position) (θ s t : ℝ) : ℝ := deriv (fun α => alignmentFlux d f Θ x α s t) θ

/-- Reversal is a loss at positive age; its gain is the age-zero renewal boundary. -/
noncomputable def reversal (rate : ℝ → ℝ) (f : Distribution) (Θ : Direction)
    (x : Position) (θ s t : ℝ) : ℝ :=
  -((if 0 < Real.cos (θ - Θ x t) then
      reversalRate rate (kineticMass (-1) f Θ x t) s else 0) +
    (if Real.cos (θ - Θ x t) < 0 then
      reversalRate rate (kineticMass 1 f Θ x t) s else 0)) * f x θ s t

/-- Transport and ageing in physical coordinates. Taking `v₀ = 1` gives (2.10). -/
noncomputable def transport (T v₀ : ℝ) (f : Distribution)
    (x : Position) (θ s t : ℝ) : ℝ :=
  deriv (fun τ => f x θ s τ) t +
    v₀ * divergence (fun y => (f y θ s t * Real.cos θ, f y θ s t * Real.sin θ)) x +
    deriv (fun a => f x θ a t) s / T

/-- The nonsingular transport-minus-reversal residual. -/
noncomputable def residual (T v₀ : ℝ) (rate : ℝ → ℝ) (f : Distribution) (Θ : Direction)
    (x : Position) (θ s t : ℝ) : ℝ := transport T v₀ f x θ s t - reversal rate f Θ x θ s t

/-- The age-zero renewal value at angle $\theta$:
$T \int_0^\infty \Lambda(m, s)\, f(x, \theta + \pi, s, t)\,ds$, where $m$ is the kinetic mass of the
negative population when $\cos(\theta - \Theta) < 0$ and of the positive population when
$\cos(\theta - \Theta) > 0$, and the rate term is $0$ on the singular rays; cells reverse to the
opposite angle at age zero. -/
noncomputable def incoming (T : ℝ) (rate : ℝ → ℝ) (f : Distribution) (Θ : Direction)
    (x : Position) (θ t : ℝ) : ℝ :=
  T * ∫ s in Ioi (0 : ℝ),
    ((if Real.cos (θ - Θ x t) < 0 then
        reversalRate rate (kineticMass (-1) f Θ x t) s else 0) +
      (if 0 < Real.cos (θ - Θ x t) then
        reversalRate rate (kineticMass 1 f Θ x t) s else 0)) * f x (θ + Real.pi) s t

/-- The scaled kinetic equation and its renewal boundary: $\Theta$ is a nematic direction of $f$;
for $s > 0$, $s \ne 1$, $t > 0$ and $\cos(\theta - \Theta) \ne 0$,
$\varepsilon\,\mathrm{transport}(f) = \mathrm{alignment}(f) + \varepsilon\,\mathrm{reversal}(f)$;
and for $t > 0$, $f$ at age zero equals the incoming renewal value. -/
def SolvesKinetic (d T v₀ ε : ℝ) (rate : ℝ → ℝ) (f : Distribution) (Θ : Direction) : Prop :=
  IsNematicDirection f Θ ∧
    (∀ x θ s t, 0 < s → s ≠ 1 → 0 < t → Real.cos (θ - Θ x t) ≠ 0 →
      ε * transport T v₀ f x θ s t =
        alignment d f Θ x θ s t + ε * reversal rate f Θ x θ s t) ∧
    ∀ x θ t, 0 < t → f x θ 0 t = incoming T rate f Θ x θ t

/-- Angular/age projection against the orientation GCI. -/
noncomputable def orientationMoment (d : ℝ) (u : Distribution) (Θ : Direction)
    (x : Position) (t : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), ∫ θ in (-Real.pi)..Real.pi, g d (θ - Θ x t) * u x θ s t

/-- Regularity of a family member: $f \ge 0$ for $s \ge 0$, $t > 0$; $f$ is $2\pi$-periodic in
$\theta$; $\Theta$ is $C^2$ for $t > 0$; for each $s \ge 0$, $f$ is $C^2$ in $(x, \theta, t)$ for
$t > 0$; $f$ is $C^1$ in $(x, \theta, s, t)$ for $s > 0$, $s \ne 1$, $t > 0$; $f$ is continuous in
age on $[0, \infty)$; the alignment flux is continuous in $\theta$; and near every $(x, t)$ with
$t > 0$ the sum $|f| + |\partial_t f| + |\partial_{x_1} f| + |\partial_{x_2} f|$ is bounded by a
function of $s$ integrable on $(0, \infty)$. -/
def Regular (d : ℝ) (f : Distribution) (Θ : Direction) : Prop :=
  (∀ x θ s t, 0 ≤ s → 0 < t → 0 ≤ f x θ s t) ∧
    (∀ x s t, 0 ≤ s → 0 < t → Function.Periodic (fun θ => f x θ s t) (2 * Real.pi)) ∧
    ContDiffOn ℝ 2 (fun p : Position × ℝ => Θ p.1 p.2) {p | 0 < p.2} ∧
    (∀ s, 0 ≤ s → ContDiffOn ℝ 2
      (fun p : (Position × ℝ) × ℝ => f p.1.1 p.1.2 s p.2) {p | 0 < p.2}) ∧
    ContDiffOn ℝ 1
      (fun p : ((Position × ℝ) × ℝ) × ℝ => f p.1.1.1 p.1.1.2 p.1.2 p.2)
      {p | 0 < p.1.2 ∧ p.1.2 ≠ 1 ∧ 0 < p.2} ∧
    (∀ x θ t, 0 < t → ContinuousOn (fun s => f x θ s t) (Ici 0)) ∧
    (∀ x s t, 0 ≤ s → 0 < t → Continuous (fun θ => alignmentFlux d f Θ x θ s t)) ∧
    ∀ x t, 0 < t → ∃ U : Set (Position × ℝ), IsOpen U ∧ (x, t) ∈ U ∧
      ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧
        ∀ p ∈ U, 0 < p.2 → ∀ s, 0 ≤ s → ∀ θ,
          |f p.1 θ s p.2| + |deriv (fun τ => f p.1 θ s τ) p.2| +
            |deriv (fun z => f (z, p.1.2) θ s p.2) p.1.1| +
            |deriv (fun z => f (p.1.1, z) θ s p.2) p.1.2| ≤ B s

/-- Integrability needed to project the kinetic equation: for $t > 0$ and $s > 0$, $s \ne 1$, the
alignment term, the residual, and their products with the angular GCI are integrable in $\theta$
over a period; their GCI projections are integrable in $s$ on $(0, \infty)$; and the incoming
renewal integrand is integrable in $s$. -/
def ProjectionIntegrable (d T v₀ : ℝ) (rate : ℝ → ℝ)
    (f : Distribution) (Θ : Direction) : Prop :=
  ∀ x t, 0 < t →
    (∀ s, 0 < s → s ≠ 1 →
      IntegrableOn (fun θ => alignment d f Θ x θ s t) (Ioc (-Real.pi) Real.pi) ∧
      IntegrableOn (fun θ => residual T v₀ rate f Θ x θ s t) (Ioc (-Real.pi) Real.pi) ∧
      IntegrableOn (fun θ => g d (θ - Θ x t) * alignment d f Θ x θ s t)
        (Ioc (-Real.pi) Real.pi) ∧
      IntegrableOn (fun θ => g d (θ - Θ x t) * residual T v₀ rate f Θ x θ s t)
        (Ioc (-Real.pi) Real.pi)) ∧
    IntegrableOn (fun s => ∫ θ in (-Real.pi)..Real.pi,
      g d (θ - Θ x t) * alignment d f Θ x θ s t) (Ioi 0) ∧
    IntegrableOn (fun s => ∫ θ in (-Real.pi)..Real.pi,
      g d (θ - Θ x t) * residual T v₀ rate f Θ x θ s t) (Ioi 0) ∧
    ∀ θ, IntegrableOn (fun s =>
      ((if Real.cos (θ - Θ x t) < 0 then
          reversalRate rate (kineticMass (-1) f Θ x t) s else 0) +
        (if 0 < Real.cos (θ - Θ x t) then
          reversalRate rate (kineticMass 1 f Θ x t) s else 0)) * f x (θ + Real.pi) s t) (Ioi 0)

/-- The formal limit passages of Proposition 2.3, as $\varepsilon \to 0^+$ at every $(x, t)$ with
$t > 0$: $\Theta^\varepsilon \to \theta_0$; $f^\varepsilon \to F$ for $s \ge 0$; for $s > 0$,
$s \ne 1$ off the singular rays, $\mathrm{alignment}(f^\varepsilon) \to \mathrm{alignment}(F)$ and
$\varepsilon\,\mathrm{residual}(f^\varepsilon) \to 0$; for $s > 0$, $s \ne 1$, the half-circle
masses of the residual converge to those of $F$; the orientation moment of the residual converges
to that of $F$; and the incoming renewal values converge. -/
def IsFormalLimit (d T v₀ : ℝ) (rate : ℝ → ℝ) (f : ℝ → Distribution)
    (Θ : ℝ → Direction) (F : Distribution) (θ₀ : Direction) : Prop :=
  ∀ x t, 0 < t →
    Tendsto (fun ε => Θ ε x t) (𝓝[>] 0) (𝓝 (θ₀ x t)) ∧
    (∀ θ s, 0 ≤ s → Tendsto (fun ε => f ε x θ s t) (𝓝[>] 0) (𝓝 (F x θ s t))) ∧
    (∀ θ s, 0 < s → s ≠ 1 → Real.cos (θ - θ₀ x t) ≠ 0 →
      Tendsto (fun ε => alignment d (f ε) (Θ ε) x θ s t)
        (𝓝[>] 0) (𝓝 (alignment d F θ₀ x θ s t)) ∧
      Tendsto (fun ε => ε * residual T v₀ rate (f ε) (Θ ε) x θ s t) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ a ∈ ({-1, 1} : Set ℝ), ∀ s, 0 < s → s ≠ 1 →
      Tendsto (fun ε => angularMass a (residual T v₀ rate (f ε) (Θ ε)) (Θ ε) x s t)
        (𝓝[>] 0) (𝓝 (angularMass a (residual T v₀ rate F θ₀) θ₀ x s t))) ∧
    Tendsto (fun ε => orientationMoment d (residual T v₀ rate (f ε) (Θ ε)) (Θ ε) x t)
      (𝓝[>] 0) (𝓝 (orientationMoment d (residual T v₀ rate F θ₀) θ₀ x t)) ∧
    ∀ θ, Tendsto (fun ε => incoming T rate (f ε) (Θ ε) x θ t)
      (𝓝[>] 0) (𝓝 (incoming T rate F θ₀ x θ t))

/-- The two-population equilibrium: $\rho_+(x, s, t)\, M_\Theta(\theta)$ where
$\cos(\theta - \Theta) > 0$, $\rho_-(x, s, t)\, M_\Theta(\theta)$ where $\cos(\theta - \Theta) < 0$,
and $0$ on the singular rays, with $M_\Theta$ the generalized von Mises distribution centred at
$\Theta$. -/
noncomputable def equilibrium (d : ℝ) (rhoPlus rhoMinus : Density) (Θ : Direction)
    (x : Position) (θ s t : ℝ) : ℝ :=
  (if 0 < Real.cos (θ - Θ x t) then rhoPlus x s t else
    if Real.cos (θ - Θ x t) < 0 then rhoMinus x s t else 0) * vonMises d (Θ x t) θ

/-- The total mass of an age density. -/
noncomputable def totalMass (ρ : Density) (x : Position) (t : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), ρ x s t

/-- The hydrodynamic system (2.17a–c) with the renewals (2.18): $\rho_\pm \ge 0$, continuous in age
on $[0, \infty)$ and integrable in age for $t > 0$; for $s > 0$, $s \ne 1$, $t > 0$,
$\partial_t \rho_\pm \pm d_1 v_0 \nabla_x \cdot (\rho_\pm v(\Theta)) + \partial_s \rho_\pm / T$
equals $-\Lambda(\bar\rho_\mp, s)\,\rho_\pm$, where $\bar\rho_\pm$ is the total mass over age; the
sum of $(\bar\rho_+ + \bar\rho_-)\,\partial_t \Theta$,
$d_2 v_0 (\bar\rho_+ - \bar\rho_-)\,(v(\Theta)\cdot\nabla_x)\Theta$ and
$\mu v_0\, (v(\Theta)^\perp \cdot \nabla_x)(\bar\rho_+ - \bar\rho_-)$ is $0$; and at age zero
$\rho_\pm = T\int_0^\infty \Lambda(\bar\rho_\pm, s)\,\rho_\mp\,ds$. -/
def SolvesHydrodynamics (d T v₀ : ℝ) (rate : ℝ → ℝ)
    (rhoPlus rhoMinus : Density) (Θ : Direction) : Prop :=
  (∀ x s t, 0 ≤ s → 0 < t → 0 ≤ rhoPlus x s t ∧ 0 ≤ rhoMinus x s t) ∧
    (∀ x t, 0 < t → ContinuousOn (fun s => rhoPlus x s t) (Ici 0) ∧
      ContinuousOn (fun s => rhoMinus x s t) (Ici 0)) ∧
    (∀ x t, 0 < t → IntegrableOn (fun s => rhoPlus x s t) (Ioi 0) ∧
      IntegrableOn (fun s => rhoMinus x s t) (Ioi 0)) ∧
    (∀ x s t, 0 < s → s ≠ 1 → 0 < t →
      deriv (fun τ => rhoPlus x s τ) t + d₁ d * v₀ *
        divergence (fun y => (rhoPlus y s t * Real.cos (Θ y t),
          rhoPlus y s t * Real.sin (Θ y t))) x + deriv (fun a => rhoPlus x a t) s / T =
          -reversalRate rate (totalMass rhoMinus x t) s * rhoPlus x s t) ∧
    (∀ x s t, 0 < s → s ≠ 1 → 0 < t →
      deriv (fun τ => rhoMinus x s τ) t - d₁ d * v₀ *
        divergence (fun y => (rhoMinus y s t * Real.cos (Θ y t),
          rhoMinus y s t * Real.sin (Θ y t))) x + deriv (fun a => rhoMinus x a t) s / T =
          -reversalRate rate (totalMass rhoPlus x t) s * rhoMinus x s t) ∧
    (∀ x t, 0 < t →
      (totalMass rhoPlus x t + totalMass rhoMinus x t) * deriv (fun τ => Θ x τ) t +
        d₂ d * v₀ * (totalMass rhoPlus x t - totalMass rhoMinus x t) *
          along (fun y => Θ y t) (velocity (Θ x t)) x +
        μ d * v₀ * along (fun y => totalMass rhoPlus y t - totalMass rhoMinus y t)
          (-Real.sin (Θ x t), Real.cos (Θ x t)) x = 0) ∧
    ∀ x t, 0 < t →
      rhoPlus x 0 t = T * ∫ s in Ioi (0 : ℝ),
        reversalRate rate (totalMass rhoPlus x t) s * rhoMinus x s t ∧
      rhoMinus x 0 t = T * ∫ s in Ioi (0 : ℝ),
        reversalRate rate (totalMass rhoMinus x t) s * rhoPlus x s t

end

section Proof

open Real

/-! ### The angular weight -/

private theorem weight_of_cos_pos {d φ : ℝ} (hφ : 0 < cos φ) :
    weight d φ = exp (-1 / (d * cos φ)) := by
  rw [weight, ite_eq_right hφ.ne', abs_of_pos hφ]

private theorem weight_pos {d φ : ℝ} (hφ : 0 < cos φ) : 0 < weight d φ := by
  rw [weight_of_cos_pos hφ]
  exact exp_pos _

private theorem weight_of_cos_eq_zero {d φ : ℝ} (hφ : cos φ = 0) : weight d φ = 0 :=
  ite_eq_left hφ

private theorem weight_zero (d : ℝ) : weight d 0 = (exp (1 / d))⁻¹ := by
  rw [weight_of_cos_pos (by simp), cos_zero, mul_one, ← exp_neg, neg_div]

private theorem weight_neg (d φ : ℝ) : weight d (-φ) = weight d φ := by
  simp [weight]

private theorem weight_add_pi (d φ : ℝ) : weight d (φ + π) = weight d φ := by
  simp [weight, cos_add_pi]

private theorem weight_nonneg (d φ : ℝ) : 0 ≤ weight d φ := by
  unfold weight
  split_ifs <;> positivity

private theorem continuous_weight {d : ℝ} (hd : 0 < d) : Continuous (weight d) := by
  have h : weight d = fun φ => expNegInvGlue (d * |cos φ|) := by
    funext φ
    by_cases hφ : cos φ = 0
    · simp [weight, hφ]
    · have hc : 0 < d * |cos φ| := by positivity
      rw [weight, ite_eq_right hφ, expNegInvGlue, ite_eq_right hc.not_ge, neg_div, one_div]
  rw [h]
  exact (expNegInvGlue.contDiff (n := 0)).continuous.comp (by fun_prop)

/-- The weight vanishes at least quadratically on the singular rays. -/
private theorem weight_le {d : ℝ} (hd : 0 < d) (φ : ℝ) : weight d φ ≤ 2 * d ^ 2 * cos φ ^ 2 := by
  by_cases hφ : cos φ = 0
  · simp [weight, hφ]
  have hx : 0 < 1 / (d * |cos φ|) := by positivity
  have h : (2 * d ^ 2 * cos φ ^ 2)⁻¹ = (1 / (d * |cos φ|)) ^ 2 / 2 := by
    rw [← sq_abs (cos φ)]
    field_simp
  rw [weight, ite_eq_right hφ, neg_div, exp_neg, inv_le_comm₀ (exp_pos _) (by positivity), h]
  linarith [quadratic_le_exp_of_nonneg hx.le]

private theorem abs_weight_le {d : ℝ} (hd : 0 < d) (φ : ℝ) : |weight d φ| ≤ 2 * d ^ 2 := by
  rw [abs_of_nonneg (weight_nonneg d φ)]
  exact (weight_le hd φ).trans (mul_le_of_le_one_right (by positivity) (cos_sq_le_one φ))

/-- Minus the logarithmic derivative of the weight on the arc `cos φ > 0`. -/
private noncomputable def tilt (d φ : ℝ) : ℝ := sin φ / (d * cos φ ^ 2)

private theorem tilt_neg (d φ : ℝ) : tilt d (-φ) = -tilt d φ := by
  simp [tilt, neg_div]

private theorem measurable_tilt_mul_weight {d : ℝ} (hd : 0 < d) :
    Measurable fun φ => tilt d φ * weight d φ := by
  unfold tilt
  exact Measurable.mul (by fun_prop) (continuous_weight hd).measurable

private theorem abs_tilt_mul_weight_le {d : ℝ} (hd : 0 < d) (φ : ℝ) :
    |tilt d φ * weight d φ| ≤ 2 * d := by
  by_cases hφ : cos φ = 0
  · simp [tilt, hφ, hd.le]
  have hc : 0 < d * cos φ ^ 2 := by positivity
  rw [tilt, abs_mul, abs_div, abs_of_nonneg (weight_nonneg d φ), abs_of_pos hc,
    div_mul_eq_mul_div, div_le_iff₀ hc]
  calc |sin φ| * weight d φ ≤ 1 * (2 * d ^ 2 * cos φ ^ 2) :=
        mul_le_mul (abs_sin_le_one φ) (weight_le hd φ) (weight_nonneg d φ) zero_le_one
    _ = _ := by ring

private theorem hasDerivAt_weight {d φ : ℝ} (hd : 0 < d) (hφ : 0 < cos φ) :
    HasDerivAt (weight d) (-tilt d φ * weight d φ) φ := by
  have h₁ : HasDerivAt (fun ψ => -1 / (d * cos ψ)) (-tilt d φ) φ := by
    refine ((hasDerivAt_const φ (-1 : ℝ)).div ((hasDerivAt_cos φ).const_mul d)
      (by positivity)).congr_deriv ?_
    rw [tilt]
    field_simp
    ring
  refine (h₁.exp.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [weight_of_cos_pos hφ]
    ring
  · filter_upwards [continuous_cos.continuousAt.eventually (lt_mem_nhds hφ)] with ψ hψ
    exact weight_of_cos_pos hψ

/-! ### The angular collision invariant -/

private theorem abs_gQuadrant_integrand_le {d : ℝ} (hd : 0 < d) {β : ℝ} (hβ : β ∈ Icc 0 (π / 2)) :
    |(∫ α in β..(π / 2), sin (2 * α) * exp (-1 / (d * cos α))) /
      (cos β ^ 2 * exp (-1 / (d * cos β)))| ≤ π := by
  have hπ := pi_pos
  rcases hβ.2.eq_or_lt with rfl | hlt
  · simp [hπ.le]
  have hc : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith [hβ.1], hlt⟩
  have hbound : ∀ α ∈ uIoc β (π / 2), ‖sin (2 * α) * exp (-1 / (d * cos α))‖ ≤
      2 * cos β * exp (-1 / (d * cos β)) := by
    intro α hα
    rw [uIoc_of_le hβ.2] at hα
    rcases hα.2.eq_or_lt with rfl | hα'
    · rw [mul_div_cancel₀ _ two_ne_zero, sin_pi, zero_mul, norm_zero]
      positivity
    have hcα : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, hα.1], hα'⟩
    have hle : cos α ≤ cos β := cos_le_cos_of_nonneg_of_le_pi hβ.1 (by linarith) hα.1.le
    have h₁ : |sin (2 * α)| ≤ 2 * cos β := by
      rw [sin_two_mul, abs_mul, abs_mul, abs_two, abs_of_pos hcα]
      nlinarith [abs_sin_le_one α, abs_nonneg (sin α)]
    have h₂ : exp (-1 / (d * cos α)) ≤ exp (-1 / (d * cos β)) := by
      rw [exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      gcongr
    rw [norm_mul, norm_eq_abs, norm_of_nonneg (exp_pos _).le]
    gcongr
  have hN := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ π / 2 - β)] at hN
  have hJ : π / 2 - β ≤ π / 2 * cos β := by
    have h := mul_le_sin (x := π / 2 - β) (by linarith) (by linarith [hβ.1])
    rw [sin_pi_div_two_sub] at h
    calc π / 2 - β = π / 2 * (2 / π * (π / 2 - β)) := by field_simp
      _ ≤ _ := by gcongr
  have hD : 0 < cos β ^ 2 * exp (-1 / (d * cos β)) := by positivity
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
  calc _ ≤ 2 * cos β * exp (-1 / (d * cos β)) * (π / 2 * cos β) := hN.trans (by gcongr)
    _ = _ := by ring

private theorem abs_gQuadrant_le {d : ℝ} (hd : 0 < d) {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) :
    |gQuadrant d θ| ≤ π * (π / 2) := by
  rw [gQuadrant, abs_neg, ← norm_eq_abs]
  calc _ ≤ π * |θ - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun β hβ => by
        rw [uIoc_of_le hθ.1] at hβ
        exact abs_gQuadrant_integrand_le hd ⟨hβ.1.le, hβ.2.trans hθ.2⟩
    _ ≤ _ := by
      rw [sub_zero, abs_of_nonneg hθ.1]
      gcongr
      exact hθ.2

private theorem continuousOn_gQuadrant {d : ℝ} (hd : 0 < d) :
    ContinuousOn (gQuadrant d) (Icc 0 (π / 2)) := by
  have hu : uIcc 0 (π / 2) = Icc 0 (π / 2) := uIcc_of_le (by positivity)
  have hN : ContinuousOn (fun β => ∫ α in β..(π / 2), sin (2 * α) * exp (-1 / (d * cos α)))
      (Icc 0 (π / 2)) := by
    rw [← hu]
    refine intervalIntegral.continuousOn_primitive_interval_left ?_
    rw [hu]
    refine IntegrableOn.of_bound (C := 1) measure_Icc_lt_top
      (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Icc fun α hα => ?_)
    have hE : exp (-1 / (d * cos α)) ≤ 1 := exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (by norm_num)
        (mul_nonneg hd.le (cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, pi_pos], hα.2⟩)))
    rw [norm_mul, norm_eq_abs, norm_of_nonneg (exp_pos _).le]
    exact (mul_le_mul (abs_sin_le_one _) hE (exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  rw [← hu]
  refine (intervalIntegral.continuousOn_primitive_interval ?_).neg
  rw [hu]
  exact IntegrableOn.of_bound (C := π) measure_Icc_lt_top
    ((hN.aestronglyMeasurable measurableSet_Icc).div₀
      (Measurable.aestronglyMeasurable (by fun_prop)))
    (ae_restrict_of_forall_mem measurableSet_Icc fun β hβ => abs_gQuadrant_integrand_le hd hβ)

private theorem arcsin_abs_sin_mem (φ : ℝ) : arcsin |sin φ| ∈ Icc 0 (π / 2) :=
  ⟨arcsin_nonneg.2 (abs_nonneg _), arcsin_le_pi_div_two _⟩

private theorem abs_g_le {d : ℝ} (hd : 0 < d) (φ : ℝ) : |g d φ| ≤ π * (π / 2) := by
  have hs (x : ℝ) : |(SignType.sign x : ℝ)| ≤ 1 := by
    rcases lt_trichotomy x 0 with h | h | h <;> simp [h]
  rw [g, abs_mul, abs_mul]
  calc _ ≤ 1 * 1 * (π * (π / 2)) := by
        gcongr
        exacts [hs _, hs _, abs_gQuadrant_le hd (arcsin_abs_sin_mem φ)]
    _ = _ := by ring

private theorem measurable_g {d : ℝ} (hd : 0 < d) : Measurable (g d) := by
  have hs : Measurable fun x : ℝ => (SignType.sign x : ℝ) := by
    have h : (fun x : ℝ => (SignType.sign x : ℝ)) =
        fun x => if 0 < x then 1 else if x < 0 then -1 else 0 := by
      funext x
      rcases lt_trichotomy x 0 with h | h | h <;> simp [h, h.not_gt]
    rw [h]
    exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  exact ((hs.comp measurable_cos).mul (hs.comp measurable_sin)).mul
    ((continuousOn_gQuadrant hd).comp_continuous (by fun_prop) arcsin_abs_sin_mem).measurable

private theorem g_neg (d φ : ℝ) : g d (-φ) = -g d φ := by
  simp [g, Left.sign_neg]

private theorem g_add_pi (d φ : ℝ) : g d (φ + π) = g d φ := by
  simp [g, cos_add_pi, sin_add_pi, Left.sign_neg]

private theorem g_of_mem {d φ : ℝ} (hφ : φ ∈ Ioo 0 (π / 2)) : g d φ = gQuadrant d φ := by
  have hs : 0 < sin φ := sin_pos_of_mem_Ioo ⟨hφ.1, by linarith [hφ.2, pi_pos]⟩
  have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], hφ.2⟩
  simp [g, sign_pos hs, sign_pos hc, abs_of_pos hs,
    arcsin_sin (by linarith [hφ.1, pi_pos]) hφ.2.le]

/-! ### Weighted angular moments -/

private theorem integral_even {H : ℝ → ℝ} (hH : ∀ φ, H (-φ) = H φ) {a : ℝ} (ha : 0 ≤ a)
    (hi : IntervalIntegrable H volume (-a) a) :
    ∫ φ in (-a)..a, H φ = 2 * ∫ φ in (0 : ℝ)..a, H φ := by
  have h0 : (0 : ℝ) ∈ uIcc (-a) a := by simp [ha]
  calc _ = (∫ φ in (-a)..(-0), H φ) + ∫ φ in (0 : ℝ)..a, H φ := by
        rw [neg_zero, intervalIntegral.integral_add_adjacent_intervals
          (hi.mono_set (uIcc_subset_uIcc_left h0)) (hi.mono_set (uIcc_subset_uIcc_right h0))]
    _ = _ := by simp only [← intervalIntegral.integral_comp_neg, hH, two_mul]

private theorem intervalIntegrable_mul_of_bound {m h : ℝ → ℝ} (hm : Measurable m)
    (hh : Measurable h) {C D : ℝ} (hC : ∀ φ, |m φ| ≤ C) (hD : ∀ φ, |h φ| ≤ D) (a b : ℝ) :
    IntervalIntegrable (fun φ => m φ * h φ) volume a b := by
  refine (intervalIntegrable_const (c := C * D)).mono_fun' (hm.mul hh).aestronglyMeasurable
    (Eventually.of_forall fun φ => ?_)
  change |m φ * h φ| ≤ C * D
  rw [abs_mul]
  exact mul_le_mul (hC φ) (hD φ) (abs_nonneg _) ((abs_nonneg _).trans (hC φ))

private theorem average_mul_normalization {d : ℝ} (hd : 0 < d)
    (hA : 0 < ∫ θ in (0 : ℝ)..(π / 2), weight d θ) (q : ℝ → ℝ) :
    average d q * normalization d = 2 * ∫ φ in (0 : ℝ)..(π / 2), q φ * weight d φ := by
  rw [normalization, integral_even (weight_neg d) (by positivity)
    ((continuous_weight hd).intervalIntegrable _ _), average]
  field_simp

private theorem integral_cos_mul_weight {d : ℝ} (hd : 0 < d)
    (hA : 0 < ∫ θ in (0 : ℝ)..(π / 2), weight d θ) :
    ∫ φ in -(π / 2)..(π / 2), cos φ * weight d φ = d₁ d * normalization d := by
  rw [d₁, average_mul_normalization hd hA]
  exact integral_even (fun φ => by rw [cos_neg, weight_neg]) (by positivity)
    ((continuous_cos.mul (continuous_weight hd)).intervalIntegrable _ _)

/-- Integration by parts: the weight vanishes at both ends of the arc. -/
private theorem integral_sin_mul_tilt_mul_weight {d : ℝ} (hd : 0 < d)
    (hA : 0 < ∫ θ in (0 : ℝ)..(π / 2), weight d θ) :
    ∫ φ in -(π / 2)..(π / 2), sin φ * (tilt d φ * weight d φ) = d₁ d * normalization d := by
  have hc : IntervalIntegrable (fun φ => cos φ * weight d φ) volume (-(π / 2)) (π / 2) :=
    (continuous_cos.mul (continuous_weight hd)).intervalIntegrable _ _
  have hs : IntervalIntegrable (fun φ => sin φ * (tilt d φ * weight d φ)) volume
      (-(π / 2)) (π / 2) :=
    intervalIntegrable_mul_of_bound measurable_sin (measurable_tilt_mul_weight hd)
      abs_sin_le_one (abs_tilt_mul_weight_le hd) _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun φ => sin φ * weight d φ)
    (f' := fun φ => cos φ * weight d φ - sin φ * (tilt d φ * weight d φ))
    (by linarith [pi_pos] : -(π / 2) ≤ π / 2)
    (continuous_sin.mul (continuous_weight hd)).continuousOn
    (fun φ hφ => ((hasDerivAt_sin φ).mul
      (hasDerivAt_weight hd (cos_pos_of_mem_Ioo hφ))).congr_deriv (by ring)) (hc.sub hs)
  rw [intervalIntegral.integral_sub hc hs, weight_neg, weight_of_cos_eq_zero cos_pi_div_two,
    mul_zero, mul_zero, sub_zero, sub_eq_zero] at h
  rw [← h, integral_cos_mul_weight hd hA]

/-- The mass of a combination of the angular profiles over an arc. -/
private theorem integral_profile {d : ℝ} (hd : 0 < d)
    (hA : 0 < ∫ θ in (0 : ℝ)..(π / 2), weight d θ) (c₁ c₂ c₃ e₁ e₂ e₃ : ℝ) :
    ∫ φ in -(π / 2)..(π / 2), ((c₁ + c₂ * cos φ + c₃ * sin φ) * weight d φ +
      (e₁ + e₂ * cos φ + e₃ * sin φ) * (tilt d φ * weight d φ)) =
      (c₁ + d₁ d * (c₂ + e₃)) * normalization d := by
  have hw := continuous_weight hd
  have ht := measurable_tilt_mul_weight hd
  have i₁ : IntervalIntegrable (fun φ => c₁ * weight d φ) volume (-(π / 2)) (π / 2) :=
    (hw.const_mul c₁).intervalIntegrable _ _
  have i₂ : IntervalIntegrable (fun φ => c₂ * (cos φ * weight d φ)) volume
      (-(π / 2)) (π / 2) :=
    ((continuous_cos.mul hw).const_mul c₂).intervalIntegrable _ _
  have i₃ : IntervalIntegrable (fun φ => e₃ * (sin φ * (tilt d φ * weight d φ))) volume
      (-(π / 2)) (π / 2) :=
    (intervalIntegrable_mul_of_bound measurable_sin ht abs_sin_le_one
      (abs_tilt_mul_weight_le hd) _ _).const_mul e₃
  have i₄ : IntervalIntegrable (fun φ => c₃ * (sin φ * weight d φ)) volume
      (-(π / 2)) (π / 2) :=
    ((continuous_sin.mul hw).const_mul c₃).intervalIntegrable _ _
  have i₅ : IntervalIntegrable (fun φ => (e₁ + e₂ * cos φ) * (tilt d φ * weight d φ)) volume
      (-(π / 2)) (π / 2) :=
    intervalIntegrable_mul_of_bound (C := |e₁| + |e₂|) (by fun_prop) ht (fun φ => by
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one φ))
      (abs_tilt_mul_weight_le hd) _ _
  have hodd := Complex.odd_integral_eq_zero (f := fun φ => c₃ * (sin φ * weight d φ) +
    (e₁ + e₂ * cos φ) * (tilt d φ * weight d φ)) (fun φ => by
      simp only [sin_neg, cos_neg, weight_neg, tilt_neg]
      ring) (π / 2)
  calc _ = ∫ φ in -(π / 2)..(π / 2), ((c₁ * weight d φ + c₂ * (cos φ * weight d φ) +
          e₃ * (sin φ * (tilt d φ * weight d φ))) + (c₃ * (sin φ * weight d φ) +
          (e₁ + e₂ * cos φ) * (tilt d φ * weight d φ))) :=
        intervalIntegral.integral_congr fun φ _ => by ring
    _ = _ := by
      rw [intervalIntegral.integral_add ((i₁.add i₂).add i₃) (i₄.add i₅), hodd,
        intervalIntegral.integral_add (i₁.add i₂) i₃, intervalIntegral.integral_add i₁ i₂,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_sin_mul_tilt_mul_weight hd hA,
        integral_cos_mul_weight hd hA, ← normalization]
      ring

/-- Against the collision invariant, an odd profile reduces to the first quadrant. -/
private theorem integral_g_mul {d : ℝ} (hd : 0 < d) {h : ℝ → ℝ} (hh : Measurable h) {D : ℝ}
    (hD : ∀ φ, |h φ| ≤ D) (hodd : ∀ φ, h (-φ) = -h φ) :
    ∫ φ in -(π / 2)..(π / 2), g d φ * h φ =
      2 * ∫ φ in (0 : ℝ)..(π / 2), gQuadrant d φ * h φ := by
  rw [integral_even (fun φ => by rw [g_neg, hodd, neg_mul_neg]) (by positivity)
    (intervalIntegrable_mul_of_bound (measurable_g hd) hh (abs_g_le hd) hD _ _)]
  congr 1
  exact intervalIntegral.integral_congr_Ioo_of_le (by positivity) fun φ hφ => by
    simp only [g_of_mem hφ]

/-- The moment of a combination of the angular profiles against the collision invariant. -/
private theorem integral_g_profile {d : ℝ} (hd : 0 < d)
    (hA : 0 < ∫ θ in (0 : ℝ)..(π / 2), weight d θ) (c₁ c₂ c₃ e₁ e₂ e₃ : ℝ) :
    ∫ φ in -(π / 2)..(π / 2), g d φ * ((c₁ + c₂ * cos φ + c₃ * sin φ) * weight d φ +
      (e₁ + e₂ * cos φ + e₃ * sin φ) * (tilt d φ * weight d φ)) =
      (c₃ * average d (fun θ => gQuadrant d θ * sin θ) +
        (e₁ * average d (fun θ => gQuadrant d θ * sin θ / cos θ ^ 2) +
          e₂ * average d (fun θ => gQuadrant d θ * sin θ / cos θ)) / d) * normalization d := by
  have hw := (continuous_weight hd).measurable
  have ht := measurable_tilt_mul_weight hd
  have hb {q h : ℝ → ℝ} {D : ℝ} (hq : ∀ φ, |q φ| ≤ 1) (hD : ∀ φ, |h φ| ≤ D) (φ : ℝ) :
      |q φ * h φ| ≤ D := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hq φ)).trans (hD φ)
  have hi {h : ℝ → ℝ} (hh : Measurable h) {D : ℝ} (hD : ∀ φ, |h φ| ≤ D) (c : ℝ) :
      IntervalIntegrable (fun φ => c * (g d φ * h φ)) volume (-(π / 2)) (π / 2) :=
    (intervalIntegrable_mul_of_bound (measurable_g hd) hh (abs_g_le hd) hD _ _).const_mul c
  have mc : Measurable fun φ => cos φ * weight d φ := measurable_cos.mul hw
  have ms : Measurable fun φ => sin φ * weight d φ := measurable_sin.mul hw
  have mct : Measurable fun φ => cos φ * (tilt d φ * weight d φ) := measurable_cos.mul ht
  have mst : Measurable fun φ => sin φ * (tilt d φ * weight d φ) := measurable_sin.mul ht
  have bs := hb abs_sin_le_one (abs_weight_le hd)
  have bct := hb abs_cos_le_one (abs_tilt_mul_weight_le hd)
  have hodd := Complex.odd_integral_eq_zero (f := fun φ => c₁ * (g d φ * weight d φ) +
    c₂ * (g d φ * (cos φ * weight d φ)) + e₃ * (g d φ * (sin φ * (tilt d φ * weight d φ))))
    (fun φ => by
      simp only [g_neg, sin_neg, cos_neg, weight_neg, tilt_neg]
      ring) (π / 2)
  have hsin : ∫ φ in -(π / 2)..(π / 2), g d φ * (sin φ * weight d φ) =
      average d (fun θ => gQuadrant d θ * sin θ) * normalization d := by
    rw [integral_g_mul hd ms bs fun φ => by rw [sin_neg, weight_neg, neg_mul],
      average_mul_normalization hd hA]
    simp only [mul_assoc]
  have htilt : ∫ φ in -(π / 2)..(π / 2), g d φ * (tilt d φ * weight d φ) =
      average d (fun θ => gQuadrant d θ * sin θ / cos θ ^ 2) * normalization d / d := by
    rw [integral_g_mul hd ht (abs_tilt_mul_weight_le hd)
      fun φ => by rw [tilt_neg, weight_neg, neg_mul], average_mul_normalization hd hA,
      mul_div_assoc, ← intervalIntegral.integral_div]
    congr 1
    refine intervalIntegral.integral_congr fun φ _ => ?_
    simp only [tilt]
    ring
  have hcos : ∫ φ in -(π / 2)..(π / 2), g d φ * (cos φ * (tilt d φ * weight d φ)) =
      average d (fun θ => gQuadrant d θ * sin θ / cos θ) * normalization d / d := by
    rw [integral_g_mul hd mct bct fun φ => by rw [cos_neg, tilt_neg, weight_neg]; ring,
      average_mul_normalization hd hA, mul_div_assoc, ← intervalIntegral.integral_div]
    congr 1
    refine intervalIntegral.integral_congr fun φ _ => ?_
    by_cases hφ : cos φ = 0
    · simp [hφ]
    · simp only [tilt]
      field_simp
  calc _ = ∫ φ in -(π / 2)..(π / 2), ((c₁ * (g d φ * weight d φ) +
          c₂ * (g d φ * (cos φ * weight d φ)) +
          e₃ * (g d φ * (sin φ * (tilt d φ * weight d φ)))) +
        (c₃ * (g d φ * (sin φ * weight d φ)) + e₁ * (g d φ * (tilt d φ * weight d φ)) +
          e₂ * (g d φ * (cos φ * (tilt d φ * weight d φ))))) :=
        intervalIntegral.integral_congr fun φ _ => by ring
    _ = _ := by
      have i₁ := hi hw (abs_weight_le hd) c₁
      have i₂ := hi mc (hb abs_cos_le_one (abs_weight_le hd)) c₂
      have i₃ := hi mst (hb abs_sin_le_one (abs_tilt_mul_weight_le hd)) e₃
      have i₄ := hi ms bs c₃
      have i₅ := hi ht (abs_tilt_mul_weight_le hd) e₁
      have i₆ := hi mct bct e₂
      rw [intervalIntegral.integral_add ((i₁.add i₂).add i₃) ((i₄.add i₅).add i₆), hodd,
        intervalIntegral.integral_add (i₄.add i₅) i₆, intervalIntegral.integral_add i₄ i₅,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hsin, htilt, hcos]
      ring

/-! ### The two arcs -/

/-- The centre of the arc of the positive (`a = 1`) or negative (`a = -1`) population. -/
private noncomputable def centre (a ψ : ℝ) : ℝ := ψ + (1 - a) * (π / 2)

private theorem centre_one (ψ : ℝ) : centre 1 ψ = ψ := by simp [centre]

private theorem centre_neg_one (ψ : ℝ) : centre (-1) ψ = ψ + π := by
  rw [centre]
  ring

section Arc

variable {a : ℝ} (ha : a = 1 ∨ a = -1)
include ha

private theorem cos_centre_add (ψ φ : ℝ) : cos (centre a ψ + φ) = a * cos (ψ + φ) := by
  rcases ha with rfl | rfl
  · rw [centre_one, one_mul]
  · rw [centre_neg_one, add_right_comm, cos_add_pi, neg_one_mul]

private theorem sin_centre_add (ψ φ : ℝ) : sin (centre a ψ + φ) = a * sin (ψ + φ) := by
  rcases ha with rfl | rfl
  · rw [centre_one, one_mul]
  · rw [centre_neg_one, add_right_comm, sin_add_pi, neg_one_mul]

private theorem cos_centre_sub (ψ φ : ℝ) : cos (centre a ψ + φ - ψ) = a * cos φ := by
  rw [add_sub_assoc, cos_centre_add ha, add_sub_cancel]

private theorem sin_centre_sub (ψ φ : ℝ) : sin (centre a ψ + φ - ψ) = a * sin φ := by
  rw [add_sub_assoc, sin_centre_add ha, add_sub_cancel]

private theorem mul_cos_sub (ψ θ : ℝ) : a * cos (θ - ψ) = cos (θ - centre a ψ) := by
  have h := cos_centre_sub ha ψ (θ - centre a ψ)
  rw [add_sub_cancel] at h
  rw [h, ← mul_assoc]
  rcases ha with rfl | rfl <;> ring

private theorem weight_centre_sub (d ψ φ : ℝ) :
    weight d (centre a ψ + φ - ψ) = weight d φ := by
  rcases ha with rfl | rfl
  · rw [centre_one, add_sub_cancel_left]
  · rw [centre_neg_one, show ψ + π + φ - ψ = φ + π by ring, weight_add_pi]

private theorem g_centre_sub (d ψ φ : ℝ) : g d (centre a ψ + φ - ψ) = g d φ := by
  rcases ha with rfl | rfl
  · rw [centre_one, add_sub_cancel_left]
  · rw [centre_neg_one, show ψ + π + φ - ψ = φ + π by ring, g_add_pi]

/-- Every angle of a half-circle lies on its arc, up to full turns. -/
private theorem exists_arc {ψ θ : ℝ} (hθ : 0 < a * cos (θ - ψ)) :
    ∃ φ ∈ Ioo (-(π / 2)) (π / 2), ∃ n : ℤ, centre a ψ + φ = θ + n * (2 * π) := by
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc two_pi_pos (θ - centre a ψ) (-(π / 2))
  rw [zsmul_eq_mul] at hn
  refine ⟨θ - centre a ψ + n * (2 * π), ⟨hn.1, lt_of_not_ge fun h => ?_⟩, n, by ring⟩
  have h₁ := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hn.2])
  rw [cos_add_int_mul_two_pi, ← mul_cos_sub ha] at h₁
  exact h₁.not_gt hθ

private theorem setIntegral_halfCircle {h : ℝ → ℝ} (hh : Function.Periodic h (2 * π)) (ψ : ℝ) :
    ∫ θ in halfCircle a ψ, h θ = ∫ φ in -(π / 2)..(π / 2), h (centre a ψ + φ) := by
  have hπ := pi_pos
  set S : Set ℝ := {θ | 0 < a * cos (θ - ψ)} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have hper : Function.Periodic (S.indicator h) (2 * π) := fun θ => by
    have hiff : θ + 2 * π ∈ S ↔ θ ∈ S := by
      simp only [hS, mem_ofPred_eq, add_sub_right_comm, cos_add_two_pi]
    by_cases hθ : θ ∈ S
    · rw [indicator_of_mem hθ, indicator_of_mem (hiff.2 hθ), hh θ]
    · rw [indicator_of_notMem hθ, indicator_of_notMem (hiff.not.2 hθ)]
  have hset : Ioc (centre a ψ - π / 2) (centre a ψ - π / 2 + 2 * π) ∩ S =
      Ioo (centre a ψ - π / 2) (centre a ψ + π / 2) := by
    ext θ
    simp only [hS, mem_inter_iff, mem_Ioc, mem_ofPred_eq, mem_Ioo, mul_cos_sub ha]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨h₁, lt_of_not_ge fun h₄ => (cos_nonpos_of_pi_div_two_le_of_le (by linarith)
        (by linarith)).not_gt h₃⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨h₁, by linarith⟩, cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩
  have h₁ := hper.intervalIntegral_add_eq (-π) (centre a ψ - π / 2)
  rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
    setIntegral_indicator hSm, setIntegral_indicator hSm, hset,
    show -π + 2 * π = π by ring] at h₁
  rw [intervalIntegral.integral_comp_add_left (fun θ => h θ),
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo, ← sub_eq_add_neg,
    ← h₁]
  rfl

end Arc

private theorem integral_period {h : ℝ → ℝ} (hh : Function.Periodic h (2 * π)) (ψ : ℝ)
    (hi : IntervalIntegrable h volume (-π) π) :
    ∫ θ in (-π)..π, h θ = (∫ φ in -(π / 2)..(π / 2), h (centre 1 ψ + φ)) +
      ∫ φ in -(π / 2)..(π / 2), h (centre (-1) ψ + φ) := by
  have e₀ : -π + 2 * π = π := by ring
  have e₁ : centre (-1) ψ + -(π / 2) = centre 1 ψ + π / 2 := by
    rw [centre_one, centre_neg_one]
    ring
  have e₂ : centre (-1) ψ + π / 2 = centre 1 ψ + -(π / 2) + 2 * π := by
    rw [centre_one, centre_neg_one]
    ring
  have hi' := hh.intervalIntegrable (t := -π) two_pi_pos.ne' (by rwa [e₀])
  have h₁ := hh.intervalIntegral_add_eq (-π) (centre 1 ψ + -(π / 2))
  rw [intervalIntegral.integral_comp_add_left (fun θ => h θ),
    intervalIntegral.integral_comp_add_left (fun θ => h θ), e₁, e₂,
    intervalIntegral.integral_add_adjacent_intervals (hi' _ _) (hi' _ _), ← h₁, e₀]

private theorem integral_congr_arc {u v : ℝ → ℝ} (h : ∀ φ ∈ Ioo (-(π / 2)) (π / 2), u φ = v φ) :
    ∫ φ in -(π / 2)..(π / 2), u φ = ∫ φ in -(π / 2)..(π / 2), v φ :=
  intervalIntegral.integral_congr_Ioo_of_le (by linarith [pi_pos]) h

private theorem measurableSet_halfCircle (a ψ : ℝ) : MeasurableSet (halfCircle a ψ) := by
  change MeasurableSet (Ioc (-π) π ∩ {θ | 0 < a * cos (θ - ψ)})
  exact measurableSet_Ioc.inter (measurableSet_lt measurable_const (by fun_prop))

private theorem countable_singular (ψ : ℝ) : {θ | cos (θ - ψ) = 0}.Countable := by
  refine (countable_range fun k : ℤ => ψ + (2 * k + 1) * π / 2).mono fun θ hθ => ?_
  obtain ⟨k, hk⟩ := cos_eq_zero_iff.1 hθ
  exact ⟨k, by linear_combination -hk⟩

/-! ### Classification of the angular equilibria -/

/-- On the arc, the equation of zero flux `sin φ * h + d * cos² φ * h' = 0` has only multiples of
the weight as solutions. -/
private theorem eq_weight_of_flux_eq_zero {d : ℝ} (hd : 0 < d) {h h' : ℝ → ℝ}
    (hh : ∀ φ ∈ Ioo (-(π / 2)) (π / 2), HasDerivAt h (h' φ) φ)
    (hJ : ∀ φ ∈ Ioo (-(π / 2)) (π / 2), sin φ * h φ + d * cos φ ^ 2 * h' φ = 0)
    {φ : ℝ} (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    h φ = h 0 * exp (1 / d) * weight d φ := by
  have hder : ∀ ψ ∈ Ioo (-(π / 2)) (π / 2), HasDerivAt (fun ψ => h ψ / weight d ψ) 0 ψ := by
    intro ψ hψ
    have hc := cos_pos_of_mem_Ioo hψ
    have hw : weight d ψ ≠ 0 := (weight_pos hc).ne'
    refine ((hh ψ hψ).div (hasDerivAt_weight hd hc) hw).congr_deriv ?_
    have h₁ : h' ψ = -tilt d ψ * h ψ := by
      rw [tilt]
      field_simp
      linarith [hJ ψ hψ]
    rw [h₁]
    ring
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun ψ hψ => (hder ψ hψ).differentiableAt.differentiableWithinAt)
    (fun ψ hψ => (hder ψ hψ).deriv) hφ
    (show (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) from ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
  simp only [weight_zero, div_inv_eq_mul] at hconst
  rw [← hconst, div_mul_cancel₀ _ (weight_pos (cos_pos_of_mem_Ioo hφ)).ne']

/-- **Degenerate angular equilibria.** Let the density be `C²` in the angle, with a continuous
alignment flux whose derivative vanishes off the singular rays. Then it is a multiple of the
angular weight on each arc: the flux is constant on the arc, and it vanishes at the end. -/
private theorem eq_weight_of_alignment_eq_zero {d : ℝ} (hd : 0 < d) {f : Distribution}
    {Θ : Direction} {x : Position} {s t : ℝ} (hf : ContDiff ℝ 2 fun θ => f x θ s t)
    (hflux : Continuous fun θ => alignmentFlux d f Θ x θ s t)
    (halign : ∀ θ, cos (θ - Θ x t) ≠ 0 → alignment d f Θ x θ s t = 0)
    {a : ℝ} (ha : a = 1 ∨ a = -1) {φ : ℝ} (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    f x (centre a (Θ x t) + φ) s t =
      f x (centre a (Θ x t)) s t * exp (1 / d) * weight d φ := by
  set c := centre a (Θ x t) with hc
  set f' := deriv fun α => f x α s t with hf'
  have hcos (φ : ℝ) : cos (c + φ - Θ x t) = a * cos φ := cos_centre_sub ha _ φ
  have hform : ∀ φ ∈ Ioo (-(π / 2)) (π / 2), alignmentFlux d f Θ x (c + φ) s t =
      sin φ * f x (c + φ) s t + d * cos φ ^ 2 * f' (c + φ) := fun φ hφ => by
    have hcφ := cos_pos_of_mem_Ioo hφ
    rw [alignmentFlux, hcos, sin_centre_sub ha]
    rcases ha with rfl | rfl <;> simp [hcφ, hf']
  have hderiv : ∀ ψ ∈ Ioo (-(π / 2)) (π / 2),
      HasDerivAt (fun φ => alignmentFlux d f Θ x (c + φ) s t) 0 ψ := fun ψ hψ => by
    have hdiff : Differentiable ℝ fun φ =>
        sin φ * f x (c + φ) s t + d * cos φ ^ 2 * f' (c + φ) :=
      (differentiable_sin.mul ((hf.differentiable two_ne_zero).comp
        (differentiable_id.const_add c))).add (((differentiable_cos.pow 2).const_mul d).mul
          (hf.differentiable_deriv_two.comp (differentiable_id.const_add c)))
    have h := ((hdiff ψ).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds hψ) hform)).hasDerivAt
    have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
    have h0 : deriv (fun α => alignmentFlux d f Θ x α s t) (c + ψ) = 0 :=
      halign _ (by simpa only [hcos] using mul_ne_zero ha0 (cos_pos_of_mem_Ioo hψ).ne')
    rwa [deriv_comp_const_add (f := fun α => alignmentFlux d f Θ x α s t), h0] at h
  have hzero : ∀ φ ∈ Ioo (-(π / 2)) (π / 2),
      sin φ * f x (c + φ) s t + d * cos φ ^ 2 * f' (c + φ) = 0 := fun φ hφ => by
    have hend : alignmentFlux d f Θ x (c + π / 2) s t = 0 := by simp [alignmentFlux, hcos]
    rw [← hform φ hφ, ← hend]
    exact (constant_of_has_deriv_right_zero
      (hflux.comp (continuous_const.add continuous_id)).continuousOn
      (fun ψ hψ => (hderiv ψ ⟨hφ.1.trans_le hψ.1, hψ.2⟩).hasDerivWithinAt) _
      (right_mem_Icc.2 hφ.2.le)).symm
  simpa only [add_zero] using eq_weight_of_flux_eq_zero hd (h := fun φ => f x (c + φ) s t)
    (h' := fun φ => f' (c + φ))
    (fun φ _ => (hf.differentiable two_ne_zero (c + φ)).hasDerivAt.comp_const_add c φ) hzero hφ

/-- A function that is `C²` at positive times has a derivative along curves. -/
private theorem hasDerivAt_curve {u : Position × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u {p | 0 < p.2})
    {γ : ℝ → Position × ℝ} {z : ℝ} (hγ : DifferentiableAt ℝ γ z) (hz : 0 < (γ z).2) :
    HasDerivAt (fun z => u (γ z)) (deriv (fun z => u (γ z)) z) z := by
  have hopen : IsOpen {p : Position × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  exact (((hu.contDiffAt (hopen.mem_nhds hz)).differentiableAt two_ne_zero).comp z hγ).hasDerivAt

/-- What the proof uses about the limit: it is regular, its alignment term vanishes off the
singular rays, and `d` and the two masses of the weight are positive. -/
private structure IsAligned (d : ℝ) (F : Distribution) (θ₀ : Direction) : Prop where
  pos : 0 < d
  normalization_pos : 0 < normalization d
  integral_pos : 0 < ∫ θ in (0 : ℝ)..(π / 2), weight d θ
  regular : Regular d F θ₀
  alignment_eq_zero : ∀ x θ s t, 0 < s → s ≠ 1 → 0 < t → cos (θ - θ₀ x t) ≠ 0 →
    alignment d F θ₀ x θ s t = 0

section Aligned

variable {d T v₀ : ℝ} {rate : ℝ → ℝ} {F : Distribution} {θ₀ : Direction}
  (h : IsAligned d F θ₀) {a : ℝ} (ha : a = 1 ∨ a = -1)
include h

private theorem IsAligned.periodic (x : Position) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    Function.Periodic (fun θ => F x θ s t) (2 * π) :=
  h.regular.2.1 x s t hs ht

private theorem IsAligned.contDiffOn_axis :
    ContDiffOn ℝ 2 (fun p : Position × ℝ => θ₀ p.1 p.2) {p | 0 < p.2} :=
  h.regular.2.2.1

private theorem IsAligned.contDiffOn {s : ℝ} (hs : 0 ≤ s) :
    ContDiffOn ℝ 2 (fun p : (Position × ℝ) × ℝ => F p.1.1 p.1.2 s p.2) {p | 0 < p.2} :=
  h.regular.2.2.2.1 s hs

private theorem IsAligned.contDiff_angle (x : Position) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    ContDiff ℝ 2 fun θ => F x θ s t := by
  rw [← contDiffOn_univ]
  exact (h.contDiffOn hs).comp (f := fun θ : ℝ => ((x, θ), t)) (by fun_prop) fun θ _ => ht

private theorem IsAligned.continuousOn_age (x : Position) (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun s => F x θ s t) (Ici 0) :=
  h.regular.2.2.2.2.2.1 x θ t ht

private theorem IsAligned.continuous_flux (x : Position) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    Continuous fun θ => alignmentFlux d F θ₀ x θ s t :=
  h.regular.2.2.2.2.2.2.1 x s t hs ht

/-- Near a point of space, the limit and its space derivatives have an integrable bound in age. -/
private theorem IsAligned.exists_bound (x : Position) {t : ℝ} (ht : 0 < t) :
    ∃ U : Set Position, IsOpen U ∧ x ∈ U ∧ ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧
      ∀ y ∈ U, ∀ s, 0 ≤ s → ∀ θ, |F y θ s t| ≤ B s ∧
        |deriv (fun z => F (z, y.2) θ s t) y.1| ≤ B s ∧
        |deriv (fun z => F (y.1, z) θ s t) y.2| ≤ B s := by
  obtain ⟨U, hU, hxU, B, hB, hbound⟩ := h.regular.2.2.2.2.2.2.2 x t ht
  refine ⟨(fun y => (y, t)) ⁻¹' U, hU.preimage (by fun_prop), hxU, B, hB, fun y hy s hs θ => ?_⟩
  have h₀ := hbound (y, t) hy ht s hs θ
  simp only at h₀
  have h₁ := abs_nonneg (F y θ s t)
  have h₂ := abs_nonneg (deriv (fun τ => F y θ s τ) t)
  have h₃ := abs_nonneg (deriv (fun z => F (z, y.2) θ s t) y.1)
  have h₄ := abs_nonneg (deriv (fun z => F (y.1, z) θ s t) y.2)
  exact ⟨by linarith, by linarith, by linarith⟩

include ha

/-- On each arc the limit is a multiple of the weight, at every age: the ages `0` and `1` follow
by continuity. -/
private theorem IsAligned.eq_weight (x : Position) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) {φ : ℝ}
    (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    F x (centre a (θ₀ x t) + φ) s t =
      F x (centre a (θ₀ x t)) s t * exp (1 / d) * weight d φ := by
  have hEq : EqOn (fun s => F x (centre a (θ₀ x t) + φ) s t)
      (fun s => F x (centre a (θ₀ x t)) s t * exp (1 / d) * weight d φ) (Ioi 0 ∩ {1}ᶜ) :=
    fun s hs => eq_weight_of_alignment_eq_zero h.pos (h.contDiff_angle x (le_of_lt hs.1) ht)
      (h.continuous_flux x (le_of_lt hs.1) ht)
      (fun θ hθ => h.alignment_eq_zero x θ s t hs.1 hs.2 ht hθ) ha hφ
  have hcont (θ : ℝ) := h.continuousOn_age x θ ht
  have hdense : Ici (0 : ℝ) ⊆ closure (Ioi 0 ∩ {1}ᶜ) := by
    rw [← closure_Ioi (0 : ℝ)]
    exact closure_minimal
      ((dense_compl_singleton (1 : ℝ)).open_subset_closure_inter isOpen_Ioi) isClosed_closure
  exact hEq.of_subset_closure (hcont _) (((hcont _).mul_const _).mul_const _)
    (fun s hs => mem_Ici.2 (le_of_lt hs.1)) hdense hs

private theorem IsAligned.angularMass_eq (x : Position) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    angularMass a F θ₀ x s t =
      F x (centre a (θ₀ x t)) s t * (exp (1 / d) * normalization d) := by
  rw [angularMass, setIntegral_halfCircle ha (h.periodic x hs ht),
    integral_congr_arc fun φ hφ => h.eq_weight ha x hs ht hφ,
    intervalIntegral.integral_const_mul, normalization, mul_assoc]

/-- On a half-circle the limit is its mass times the generalized von Mises distribution. -/
private theorem IsAligned.eq_mass_mul_vonMises (x : Position) {θ s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 < t) (hθ : 0 < a * cos (θ - θ₀ x t)) :
    F x θ s t = angularMass a F θ₀ x s t * vonMises d (θ₀ x t) θ := by
  obtain ⟨φ, hφ, n, hn⟩ := exists_arc ha hθ
  have h₁ : F x θ s t = F x (centre a (θ₀ x t) + φ) s t := by
    rw [hn]
    exact ((h.periodic x hs ht).int_mul n θ).symm
  have h₂ : weight d (θ - θ₀ x t) = weight d φ := by
    rw [← weight_centre_sub ha d (θ₀ x t) φ, hn, add_sub_right_comm, weight, weight,
      cos_add_int_mul_two_pi]
  have hZ := h.normalization_pos
  rw [h₁, h.eq_weight ha x hs ht hφ, h.angularMass_eq ha x hs ht, vonMises, h₂]
  field_simp

omit ha

/-- **The limit is an equilibrium.** At every age and angle, the limit is the two-population
equilibrium built from its own half-circle masses. -/
private theorem IsAligned.eq_equilibrium (x : Position) (θ : ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 < t) :
    F x θ s t = equilibrium d (angularMass 1 F θ₀) (angularMass (-1) F θ₀) θ₀ x θ s t := by
  have hpos {θ : ℝ} (hθ : 0 < cos (θ - θ₀ x t)) :=
    h.eq_mass_mul_vonMises (Or.inl rfl) x hs ht (by rwa [one_mul])
  have hneg {θ : ℝ} (hθ : cos (θ - θ₀ x t) < 0) :=
    h.eq_mass_mul_vonMises (Or.inr rfl) x hs ht (by linarith : 0 < -1 * cos (θ - θ₀ x t))
  rcases lt_trichotomy (cos (θ - θ₀ x t)) 0 with hθ | hθ | hθ
  · rw [equilibrium, ite_eq_right hθ.not_gt, ite_eq_left hθ, hneg hθ]
  · -- on a singular ray, bound the limit by a multiple of the weight and use continuity
    set M := |angularMass 1 F θ₀ x s t| + |angularMass (-1) F θ₀ x s t|
    have hclosed : IsClosed {θ | |F x θ s t| ≤ M * vonMises d (θ₀ x t) θ} := by
      refine isClosed_le (h.contDiff_angle x hs ht).continuous.abs ?_
      unfold vonMises
      exact continuous_const.mul
        (((continuous_weight h.pos).comp (continuous_sub_right _)).div_const _)
    have hsub : {θ | cos (θ - θ₀ x t) = 0}ᶜ ⊆ {θ | |F x θ s t| ≤ M * vonMises d (θ₀ x t) θ} :=
      fun θ hθ => by
        have hv : 0 ≤ vonMises d (θ₀ x t) θ :=
          div_nonneg (weight_nonneg _ _) h.normalization_pos.le
        change |F x θ s t| ≤ M * vonMises d (θ₀ x t) θ
        rcases lt_or_gt_of_ne (show cos (θ - θ₀ x t) ≠ 0 from hθ) with hθ | hθ
        · rw [hneg hθ, abs_mul, abs_of_nonneg hv]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) hv
        · rw [hpos hθ, abs_mul, abs_of_nonneg hv]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hv
    have hle : |F x θ s t| ≤ M * vonMises d (θ₀ x t) θ :=
      closure_minimal hsub hclosed ((countable_singular (θ₀ x t)).dense_compl ℝ θ)
    rw [vonMises, weight_of_cos_eq_zero hθ, zero_div, mul_zero, abs_nonpos_iff] at hle
    rw [hle, equilibrium, vonMises, weight_of_cos_eq_zero hθ, zero_div, mul_zero]
  · rw [equilibrium, ite_eq_left hθ, hpos hθ]

/-! ### Derivatives of the equilibrium -/

include ha

private theorem IsAligned.contDiffOn_angularMass {s : ℝ} (hs : 0 ≤ s) :
    ContDiffOn ℝ 2 (fun p : Position × ℝ => angularMass a F θ₀ p.1 s p.2) {p | 0 < p.2} := by
  have h₁ : ContDiffOn ℝ 2 (fun p : Position × ℝ => centre a (θ₀ p.1 p.2)) {p | 0 < p.2} :=
    h.contDiffOn_axis.add contDiffOn_const
  have h₂ : ContDiffOn ℝ 2 (fun p : Position × ℝ => F p.1 (centre a (θ₀ p.1 p.2)) s p.2)
      {p | 0 < p.2} :=
    (h.contDiffOn hs).comp
      (f := fun p : Position × ℝ => ((p.1, centre a (θ₀ p.1 p.2)), p.2))
      ((contDiffOn_fst.prodMk h₁).prodMk contDiffOn_snd) fun p hp => hp
  exact (h₂.mul contDiffOn_const).congr fun p hp => h.angularMass_eq ha p.1 hs hp

/-- Along a curve in space and time, at a fixed angle of the arc: the derivative of the limit
comes from its mass and from the motion of the axis. -/
private theorem IsAligned.deriv_curve {s : ℝ} (hs : 0 ≤ s) {γ : ℝ → Position × ℝ} {z₀ : ℝ}
    (hγ : DifferentiableAt ℝ γ z₀) (h0 : 0 < (γ z₀).2) {φ : ℝ}
    (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    deriv (fun z => F (γ z).1 (centre a (θ₀ (γ z₀).1 (γ z₀).2) + φ) s (γ z).2) z₀ =
      (deriv (fun z => angularMass a F θ₀ (γ z).1 s (γ z).2) z₀ +
        angularMass a F θ₀ (γ z₀).1 s (γ z₀).2 *
          deriv (fun z => θ₀ (γ z).1 (γ z).2) z₀ * tilt d φ) * (weight d φ / normalization d) := by
  set ϑ : ℝ → ℝ := fun z => θ₀ (γ z).1 (γ z).2 with hϑ
  have hρ := hasDerivAt_curve (h.contDiffOn_angularMass ha hs) hγ h0
  have hϑ' : HasDerivAt ϑ (deriv ϑ z₀) z₀ := hasDerivAt_curve h.contDiffOn_axis hγ h0
  have hφ' := cos_pos_of_mem_Ioo hφ
  have hval : φ + ϑ z₀ - ϑ z₀ = φ := add_sub_cancel_right _ _
  have hw : HasDerivAt (fun z => weight d (φ + ϑ z₀ - ϑ z))
      (-tilt d φ * weight d φ * -deriv ϑ z₀) z₀ := by
    have hw₀ : HasDerivAt (weight d) (-tilt d φ * weight d φ) (φ + ϑ z₀ - ϑ z₀) := by
      rw [hval]
      exact hasDerivAt_weight h.pos hφ'
    exact hw₀.comp z₀ (hϑ'.const_sub (φ + ϑ z₀))
  have hcos : ∀ᶠ z in 𝓝 z₀, 0 < cos (φ + ϑ z₀ - ϑ z) := by
    have hc : ContinuousAt (fun z => cos (φ + ϑ z₀ - ϑ z)) z₀ :=
      continuous_cos.continuousAt.comp (continuousAt_const.sub hϑ'.continuousAt)
    exact hc.eventually (lt_mem_nhds (by simpa only [hval] using hφ'))
  have htime : ∀ᶠ z in 𝓝 z₀, 0 < (γ z).2 :=
    (continuous_snd.continuousAt.comp hγ.continuousAt).eventually (lt_mem_nhds h0)
  refine (((hρ.mul hw).div_const (normalization d)).congr_of_eventuallyEq ?_).deriv.trans ?_
  · filter_upwards [hcos, htime] with z hz ht
    have hshift : centre a (ϑ z₀) + φ = centre a (ϑ z) + (φ + ϑ z₀ - ϑ z) := by
      simp only [centre]
      ring
    change F (γ z).1 (centre a (ϑ z₀) + φ) s (γ z).2 =
      angularMass a F θ₀ (γ z).1 s (γ z).2 * weight d (φ + ϑ z₀ - ϑ z) / normalization d
    rw [hshift, h.eq_mass_mul_vonMises ha _ hs ht (by
      rw [mul_cos_sub ha, add_sub_cancel_left]; exact hz), vonMises, weight_centre_sub ha,
      mul_div_assoc]
  · rw [hval]
    ring

/-- The residual of the equilibrium on an arc, as a combination of the angular profiles. -/
private theorem IsAligned.residual_arc (x : Position) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {φ : ℝ}
    (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    residual T v₀ rate F θ₀ x (centre a (θ₀ x t) + φ) s t =
      ((deriv (fun τ => angularMass a F θ₀ x s τ) t +
            deriv (fun α => angularMass a F θ₀ x α t) s / T +
            reversalRate rate (kineticMass (-a) F θ₀ x t) s * angularMass a F θ₀ x s t +
          v₀ * a * along (fun y => angularMass a F θ₀ y s t) (velocity (θ₀ x t)) x * cos φ +
          v₀ * a * along (fun y => angularMass a F θ₀ y s t) (-sin (θ₀ x t), cos (θ₀ x t)) x *
            sin φ) * weight d φ +
        (angularMass a F θ₀ x s t * deriv (fun τ => θ₀ x τ) t +
          v₀ * a * angularMass a F θ₀ x s t * along (fun y => θ₀ y t) (velocity (θ₀ x t)) x *
            cos φ +
          v₀ * a * angularMass a F θ₀ x s t *
            along (fun y => θ₀ y t) (-sin (θ₀ x t), cos (θ₀ x t)) x * sin φ) *
          (tilt d φ * weight d φ)) / normalization d := by
  have hc := cos_pos_of_mem_Ioo hφ
  have hpos : 0 < a * cos (centre a (θ₀ x t) + φ - θ₀ x t) := by
    rwa [mul_cos_sub ha, add_sub_cancel_left]
  have hF (α : ℝ) (hα : 0 ≤ α) : F x (centre a (θ₀ x t) + φ) α t =
      angularMass a F θ₀ x α t * (weight d φ / normalization d) := by
    rw [h.eq_mass_mul_vonMises ha x hα ht hpos, vonMises, weight_centre_sub ha]
  have hT := h.deriv_curve ha hs.le (γ := fun τ => (x, τ)) (z₀ := t) (by fun_prop) ht hφ
  have hX := h.deriv_curve ha hs.le (γ := fun z => ((z, x.2), t)) (z₀ := x.1) (by fun_prop) ht hφ
  have hY := h.deriv_curve ha hs.le (γ := fun z => ((x.1, z), t)) (z₀ := x.2) (by fun_prop) ht hφ
  have hS : deriv (fun α => F x (centre a (θ₀ x t) + φ) α t) s =
      deriv (fun α => angularMass a F θ₀ x α t) s * (weight d φ / normalization d) := by
    rw [← deriv_mul_const_field]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [lt_mem_nhds hs] with α hα using hF α hα.le
  have hrev : reversal rate F θ₀ x (centre a (θ₀ x t) + φ) s t =
      -(reversalRate rate (kineticMass (-a) F θ₀ x t) s *
        (angularMass a F θ₀ x s t * (weight d φ / normalization d))) := by
    rw [reversal, hF s hs.le, cos_centre_sub ha]
    rcases ha with rfl | rfl
    · rw [one_mul, ite_eq_left hc, ite_eq_right hc.not_gt, add_zero, neg_mul]
    · rw [neg_one_mul, ite_eq_right (by linarith), ite_eq_left (by linarith), neg_neg, zero_add,
        neg_mul]
  simp only [residual, transport, divergence, along, velocity, deriv_mul_const_field] at hT hX hY ⊢
  rw [hrev, hS, hT, hX, hY, cos_centre_add ha, sin_centre_add ha, cos_add, sin_add]
  ring

private theorem IsAligned.divergence_mass (x : Position) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    divergence (fun y => (angularMass a F θ₀ y s t * cos (θ₀ y t),
      angularMass a F θ₀ y s t * sin (θ₀ y t))) x =
      along (fun y => angularMass a F θ₀ y s t) (velocity (θ₀ x t)) x +
        angularMass a F θ₀ x s t *
          along (fun y => θ₀ y t) (-sin (θ₀ x t), cos (θ₀ x t)) x := by
  have hρ := h.contDiffOn_angularMass ha hs
  have hX : HasDerivAt (fun z => angularMass a F θ₀ (z, x.2) s t * cos (θ₀ (z, x.2) t))
      (deriv (fun z => angularMass a F θ₀ (z, x.2) s t) x.1 * cos (θ₀ x t) +
        angularMass a F θ₀ x s t *
          (-sin (θ₀ x t) * deriv (fun z => θ₀ (z, x.2) t) x.1)) x.1 :=
    (hasDerivAt_curve hρ (γ := fun z => ((z, x.2), t)) (z := x.1) (by fun_prop) ht).mul
      (hasDerivAt_curve h.contDiffOn_axis (γ := fun z => ((z, x.2), t)) (z := x.1)
        (by fun_prop) ht).cos
  have hY : HasDerivAt (fun z => angularMass a F θ₀ (x.1, z) s t * sin (θ₀ (x.1, z) t))
      (deriv (fun z => angularMass a F θ₀ (x.1, z) s t) x.2 * sin (θ₀ x t) +
        angularMass a F θ₀ x s t *
          (cos (θ₀ x t) * deriv (fun z => θ₀ (x.1, z) t) x.2)) x.2 :=
    (hasDerivAt_curve hρ (γ := fun z => ((x.1, z), t)) (z := x.2) (by fun_prop) ht).mul
      (hasDerivAt_curve h.contDiffOn_axis (γ := fun z => ((x.1, z), t)) (z := x.2)
        (by fun_prop) ht).sin
  simp only [divergence, along, velocity]
  rw [hX.deriv, hY.deriv]
  ring

/-! ### Moments of the residual -/

omit ha

private theorem IsAligned.residual_periodic (x : Position) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Function.Periodic (fun θ => residual T v₀ rate F θ₀ x θ s t) (2 * π) := by
  intro θ
  have hper (y : Position) {α τ : ℝ} (hα : 0 ≤ α) (hτ : 0 < τ) :
      F y (θ + 2 * π) α τ = F y θ α τ := h.periodic y hα hτ θ
  have h₁ : deriv (fun τ => F x (θ + 2 * π) s τ) t = deriv (fun τ => F x θ s τ) t := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [lt_mem_nhds ht] with τ hτ using hper x hs.le hτ
  have h₂ : deriv (fun α => F x (θ + 2 * π) α t) s = deriv (fun α => F x θ α t) s := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [lt_mem_nhds hs] with α hα using hper x hα.le ht
  simp only [residual, transport, divergence, reversal, h₁, h₂, add_sub_right_comm,
    cos_add_two_pi, sin_add_two_pi, hper _ hs.le ht]

include ha in
/-- If the half-circle mass of the residual vanishes, the mass equation of that population
holds. -/
private theorem IsAligned.mass_equation (x : Position) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hm : angularMass a (residual T v₀ rate F θ₀) θ₀ x s t = 0) :
    deriv (fun τ => angularMass a F θ₀ x s τ) t + a * (d₁ d * v₀ *
        divergence (fun y => (angularMass a F θ₀ y s t * cos (θ₀ y t),
          angularMass a F θ₀ y s t * sin (θ₀ y t))) x) +
        deriv (fun α => angularMass a F θ₀ x α t) s / T =
      -reversalRate rate (kineticMass (-a) F θ₀ x t) s * angularMass a F θ₀ x s t := by
  rw [angularMass, setIntegral_halfCircle ha (h.residual_periodic x hs ht),
    integral_congr_arc fun φ hφ => h.residual_arc ha x hs ht hφ, intervalIntegral.integral_div,
    integral_profile h.pos h.integral_pos,
    mul_div_cancel_right₀ _ h.normalization_pos.ne'] at hm
  rw [h.divergence_mass ha x hs.le ht]
  linear_combination hm

/-- The moment of the residual against the collision invariant at one age. -/
private theorem IsAligned.integral_g_residual (x : Position) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hi : IntegrableOn (fun θ => g d (θ - θ₀ x t) * residual T v₀ rate F θ₀ x θ s t)
      (Ioc (-π) π)) :
    ∫ θ in (-π)..π, g d (θ - θ₀ x t) * residual T v₀ rate F θ₀ x θ s t =
      v₀ * (along (fun y => angularMass 1 F θ₀ y s t) (-sin (θ₀ x t), cos (θ₀ x t)) x -
          along (fun y => angularMass (-1) F θ₀ y s t) (-sin (θ₀ x t), cos (θ₀ x t)) x) *
          average d (fun θ => gQuadrant d θ * sin θ) +
        ((angularMass 1 F θ₀ x s t + angularMass (-1) F θ₀ x s t) * deriv (fun τ => θ₀ x τ) t *
              average d (fun θ => gQuadrant d θ * sin θ / cos θ ^ 2) +
          v₀ * (angularMass 1 F θ₀ x s t - angularMass (-1) F θ₀ x s t) *
            along (fun y => θ₀ y t) (velocity (θ₀ x t)) x *
              average d (fun θ => gQuadrant d θ * sin θ / cos θ)) / d := by
  have hper : Function.Periodic
      (fun θ => g d (θ - θ₀ x t) * residual T v₀ rate F θ₀ x θ s t) (2 * π) := fun θ => by
    have hres := h.residual_periodic (T := T) (v₀ := v₀) (rate := rate) x hs ht θ
    simp only at hres ⊢
    rw [hres, show θ + 2 * π - θ₀ x t = θ - θ₀ x t + π + π by ring, g_add_pi, g_add_pi]
  have harc {a : ℝ} (ha : a = 1 ∨ a = -1) : ∫ φ in -(π / 2)..(π / 2),
      g d (centre a (θ₀ x t) + φ - θ₀ x t) *
        residual T v₀ rate F θ₀ x (centre a (θ₀ x t) + φ) s t =
      v₀ * a * along (fun y => angularMass a F θ₀ y s t) (-sin (θ₀ x t), cos (θ₀ x t)) x *
          average d (fun θ => gQuadrant d θ * sin θ) +
        (angularMass a F θ₀ x s t * deriv (fun τ => θ₀ x τ) t *
            average d (fun θ => gQuadrant d θ * sin θ / cos θ ^ 2) +
          v₀ * a * angularMass a F θ₀ x s t * along (fun y => θ₀ y t) (velocity (θ₀ x t)) x *
            average d (fun θ => gQuadrant d θ * sin θ / cos θ)) / d := by
    rw [integral_congr_arc fun φ hφ => by
      rw [g_centre_sub ha, h.residual_arc ha x hs ht hφ, ← mul_div_assoc],
      intervalIntegral.integral_div, integral_g_profile h.pos h.integral_pos,
      mul_div_cancel_right₀ _ h.normalization_pos.ne']
  rw [integral_period hper (θ₀ x t) ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by linarith [pi_pos])).2 hi), harc (Or.inl rfl), harc (Or.inr rfl)]
  ring

/-! ### Integration over the ages -/

include ha

private theorem IsAligned.continuousOn_mass (x : Position) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun s => angularMass a F θ₀ x s t) (Ici 0) :=
  ((h.continuousOn_age x _ ht).mul_const _).congr fun _ hs => h.angularMass_eq ha x hs ht

private theorem IsAligned.aestronglyMeasurable_mass (x : Position) {t : ℝ} (ht : 0 < t) :
    AEStronglyMeasurable (fun s => angularMass a F θ₀ x s t) (volume.restrict (Ioi 0)) :=
  ((h.continuousOn_mass ha x ht).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi

private theorem IsAligned.integrableOn_mass (x : Position) {t : ℝ} (ht : 0 < t) {B : ℝ → ℝ}
    (hB : IntegrableOn B (Ioi 0)) (hF : ∀ s, 0 ≤ s → ∀ θ, |F x θ s t| ≤ B s) :
    IntegrableOn (fun s => angularMass a F θ₀ x s t) (Ioi 0) := by
  have hK : 0 < exp (1 / d) * normalization d := mul_pos (exp_pos _) h.normalization_pos
  refine (hB.mul_const (exp (1 / d) * normalization d)).mono' (h.aestronglyMeasurable_mass ha x ht)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
  rw [h.angularMass_eq ha x (le_of_lt hs) ht, norm_mul, norm_of_nonneg hK.le]
  exact mul_le_mul_of_nonneg_right (hF s (le_of_lt hs) _) hK.le

/-- The derivative of a half-circle mass is a multiple of that of the density at the centre of the
arc, where the weight is stationary. -/
private theorem IsAligned.deriv_mass {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) {γ : ℝ → Position}
    (hγ : Differentiable ℝ γ) (z : ℝ) :
    deriv (fun z => angularMass a F θ₀ (γ z) s t) z =
      deriv (fun z' => F (γ z') (centre a (θ₀ (γ z) t) + 0) s t) z *
        (exp (1 / d) * normalization d) := by
  have hD : deriv (fun z' => F (γ z') (centre a (θ₀ (γ z) t) + 0) s t) z =
      (deriv (fun z => angularMass a F θ₀ (γ z) s t) z +
        angularMass a F θ₀ (γ z) s t * deriv (fun z => θ₀ (γ z) t) z * tilt d 0) *
          (weight d 0 / normalization d) :=
    h.deriv_curve ha hs (γ := fun z => (γ z, t)) ((hγ z).prodMk (differentiableAt_const t)) ht
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hZ := h.normalization_pos
  rw [hD, tilt, sin_zero, zero_div, mul_zero, add_zero, weight_zero]
  field_simp

/-- The total mass of a population is differentiated under the age integral. -/
private theorem IsAligned.hasDerivAt_totalMass {t : ℝ} (ht : 0 < t) {γ : ℝ → Position}
    (hγ : Differentiable ℝ γ) {z₀ : ℝ} {B : ℝ → ℝ} (hB : IntegrableOn B (Ioi 0))
    (hF : ∀ᶠ z in 𝓝 z₀, ∀ s, 0 ≤ s → ∀ θ,
      |F (γ z) θ s t| ≤ B s ∧ |deriv (fun z => F (γ z) θ s t) z| ≤ B s) :
    IntegrableOn (fun s => deriv (fun z => angularMass a F θ₀ (γ z) s t) z₀) (Ioi 0) ∧
      HasDerivAt (fun z => totalMass (angularMass a F θ₀) (γ z) t)
        (∫ s in Ioi (0 : ℝ), deriv (fun z => angularMass a F θ₀ (γ z) s t) z₀) z₀ := by
  have hK : 0 < exp (1 / d) * normalization d := mul_pos (exp_pos _) h.normalization_pos
  have hdiff {s : ℝ} (hs : 0 ≤ s) (z : ℝ) : HasDerivAt (fun z => angularMass a F θ₀ (γ z) s t)
      (deriv (fun z => angularMass a F θ₀ (γ z) s t) z) z :=
    hasDerivAt_curve (h.contDiffOn_angularMass ha hs) (γ := fun z => (γ z, t))
      ((hγ z).prodMk (differentiableAt_const t)) ht
  have hmeas : AEStronglyMeasurable (fun s => deriv (fun z => angularMass a F θ₀ (γ z) s t) z₀)
      (volume.restrict (Ioi 0)) := by
    have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).ne'⟩
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) s => (1 / ((n : ℝ) + 1))⁻¹ •
        (angularMass a F θ₀ (γ (z₀ + 1 / ((n : ℝ) + 1))) s t - angularMass a F θ₀ (γ z₀) s t))
      (fun n => ((h.aestronglyMeasurable_mass ha _ ht).sub
        (h.aestronglyMeasurable_mass ha _ ht)).const_smul (1 / ((n : ℝ) + 1))⁻¹)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
        (hdiff (le_of_lt hs) z₀).tendsto_slope_zero.comp hseq)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le hF
    (Eventually.of_forall fun z => h.aestronglyMeasurable_mass ha (γ z) ht)
    (h.integrableOn_mass ha (γ z₀) ht hB fun s hs θ => (hF.self_of_nhds s hs θ).1) hmeas
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs z hz => ?_)
    (hB.mul_const (exp (1 / d) * normalization d))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs z _ => hdiff (le_of_lt hs) z)
  rw [h.deriv_mass ha (le_of_lt hs) ht hγ z, norm_mul, norm_of_nonneg hK.le]
  exact mul_le_mul_of_nonneg_right (hz s (le_of_lt hs) _).2 hK.le

/-- The renewal of each population at age zero, read at the centre of its arc. -/
private theorem IsAligned.renewal (x : Position) {t : ℝ} (ht : 0 < t)
    (hinc : ∀ θ, F x θ 0 t = incoming T rate F θ₀ x θ t) :
    angularMass a F θ₀ x 0 t = T * ∫ s in Ioi (0 : ℝ),
      reversalRate rate (kineticMass a F θ₀ x t) s * angularMass (-a) F θ₀ x s t := by
  have ha' : -a = 1 ∨ -a = -1 := by rcases ha with rfl | rfl <;> simp
  have hcos : cos (centre a (θ₀ x t) - θ₀ x t) = a := by
    simpa using cos_centre_sub ha (θ₀ x t) 0
  have hopp {s : ℝ} (hs : 0 ≤ s) :
      F x (centre a (θ₀ x t) + π) s t = F x (centre (-a) (θ₀ x t)) s t := by
    rcases ha with rfl | rfl
    · rw [centre_one, centre_neg_one]
    · rw [neg_neg, centre_one, centre_neg_one, add_assoc, ← two_mul]
      exact h.periodic x hs ht _
  have hrate (s : ℝ) : ((if a < 0 then reversalRate rate (kineticMass (-1) F θ₀ x t) s else 0) +
      if 0 < a then reversalRate rate (kineticMass 1 F θ₀ x t) s else 0) =
        reversalRate rate (kineticMass a F θ₀ x t) s := by
    rcases ha with rfl | rfl <;> norm_num
  rw [h.angularMass_eq ha x le_rfl ht, hinc, incoming, mul_assoc, ← integral_mul_const]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  simp only [hcos, hrate, hopp (le_of_lt hs), h.angularMass_eq ha' x (le_of_lt hs) ht, mul_assoc]

omit ha

/-- If the orientation moment of the residual vanishes, the equation of the mean axis holds. -/
private theorem IsAligned.orientation_equation
    (hDen : average d (fun θ => gQuadrant d θ * sin θ / cos θ ^ 2) ≠ 0)
    (hI : ProjectionIntegrable d T v₀ rate F θ₀) (x : Position) {t : ℝ} (ht : 0 < t)
    (hm : orientationMoment d (residual T v₀ rate F θ₀) θ₀ x t = 0) :
    (totalMass (angularMass 1 F θ₀) x t + totalMass (angularMass (-1) F θ₀) x t) *
        deriv (fun τ => θ₀ x τ) t +
      d₂ d * v₀ *
        (totalMass (angularMass 1 F θ₀) x t - totalMass (angularMass (-1) F θ₀) x t) *
          along (fun y => θ₀ y t) (velocity (θ₀ x t)) x +
        μ d * v₀ * along (fun y => totalMass (angularMass 1 F θ₀) y t -
          totalMass (angularMass (-1) F θ₀) y t) (-sin (θ₀ x t), cos (θ₀ x t)) x = 0 := by
  have hd := h.pos
  obtain ⟨U, hU, hxU, B, hB, hF⟩ := h.exists_bound x ht
  have hint {a : ℝ} (ha : a = 1 ∨ a = -1) :=
    h.integrableOn_mass ha x ht hB fun s hs θ => (hF x hxU s hs θ).1
  have hX {a : ℝ} (ha : a = 1 ∨ a = -1) := h.hasDerivAt_totalMass ha ht
    (γ := fun z => (z, x.2)) (z₀ := x.1) (by fun_prop) hB (by
      have hγ : ContinuousAt (fun z : ℝ => (z, x.2)) x.1 := by fun_prop
      filter_upwards [hγ.preimage_mem_nhds (hU.mem_nhds hxU)] with z hz s hs θ
      exact ⟨(hF _ hz s hs θ).1, (hF _ hz s hs θ).2.1⟩)
  have hY {a : ℝ} (ha : a = 1 ∨ a = -1) := h.hasDerivAt_totalMass ha ht
    (γ := fun z => (x.1, z)) (z₀ := x.2) (by fun_prop) hB (by
      have hγ : ContinuousAt (fun z : ℝ => (x.1, z)) x.2 := by fun_prop
      filter_upwards [hγ.preimage_mem_nhds (hU.mem_nhds hxU)] with z hz s hs θ
      exact ⟨(hF _ hz s hs θ).1, (hF _ hz s hs θ).2.2⟩)
  obtain ⟨p₀, n₀⟩ := And.intro (hint (Or.inl rfl)) (hint (Or.inr rfl))
  obtain ⟨⟨p₁, p₁'⟩, n₁, n₁'⟩ := And.intro (hX (Or.inl rfl)) (hX (Or.inr rfl))
  obtain ⟨⟨p₂, p₂'⟩, n₂, n₂'⟩ := And.intro (hY (Or.inl rfl)) (hY (Or.inr rfl))
  rw [d₂, μ]
  set A₀ := average d fun θ => gQuadrant d θ * sin θ with hA₀
  set A₁ := average d fun θ => gQuadrant d θ * sin θ / cos θ with hA₁
  set A₂ := average d fun θ => gQuadrant d θ * sin θ / cos θ ^ 2 with hA₂
  set τ := deriv (fun τ => θ₀ x τ) t with hτ
  set W := along (fun y => θ₀ y t) (velocity (θ₀ x t)) x with hW
  have hm' : orientationMoment d (residual T v₀ rate F θ₀) θ₀ x t =
      ∫ s in Ioi (0 : ℝ), ((τ * A₂ + v₀ * W * A₁) / d * angularMass 1 F θ₀ x s t +
        (τ * A₂ - v₀ * W * A₁) / d * angularMass (-1) F θ₀ x s t +
        -(v₀ * A₀ * sin (θ₀ x t)) * (deriv (fun z => angularMass 1 F θ₀ (z, x.2) s t) x.1 -
          deriv (fun z => angularMass (-1) F θ₀ (z, x.2) s t) x.1) +
        v₀ * A₀ * cos (θ₀ x t) * (deriv (fun z => angularMass 1 F θ₀ (x.1, z) s t) x.2 -
          deriv (fun z => angularMass (-1) F θ₀ (x.1, z) s t) x.2)) := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with s hs1 hs
    rw [h.integral_g_residual x hs ht ((hI x t ht).1 s hs hs1).2.2.2, ← hA₀, ← hA₁, ← hA₂, ← hτ,
      ← hW]
    simp only [along]
    ring
  rw [hm, integral_add (((p₀.const_mul _).fun_add (n₀.const_mul _)).fun_add
      ((p₁.fun_sub n₁).const_mul _)) ((p₂.fun_sub n₂).const_mul _),
    integral_add ((p₀.const_mul _).fun_add (n₀.const_mul _)) ((p₁.fun_sub n₁).const_mul _),
    integral_add (p₀.const_mul _) (n₀.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_sub p₁ n₁, integral_sub p₂ n₂] at hm'
  simp only [along]
  rw [(p₁'.fun_sub n₁').deriv, (p₂'.fun_sub n₂').deriv, totalMass, totalMass]
  field_simp at hm' ⊢
  linear_combination -hm'

end Aligned

/-! ### The limit passages -/

section Limit

variable {d T v₀ : ℝ} {rate : ℝ → ℝ} {f : ℝ → Distribution} {Θ : ℝ → Direction}
  {F : Distribution} {θ₀ : Direction}

private theorem alignment_eq_mul_residual {ε : ℝ} {f : Distribution} {Θ : Direction}
    (h : SolvesKinetic d T v₀ ε rate f Θ) {x : Position} {θ s t : ℝ} (hs : 0 < s) (hs1 : s ≠ 1)
    (ht : 0 < t) (hθ : cos (θ - Θ x t) ≠ 0) :
    alignment d f Θ x θ s t = ε * residual T v₀ rate f Θ x θ s t := by
  rw [residual, mul_sub, h.2.1 x θ s t hs hs1 ht hθ, add_sub_cancel_right]

variable (hKinetic : ∀ ε, 0 < ε → SolvesKinetic d T v₀ ε rate (f ε) (Θ ε))
  (hLimit : IsFormalLimit d T v₀ rate f Θ F θ₀)
include hKinetic hLimit

private theorem alignment_limit (x : Position) (θ s t : ℝ) (hs : 0 < s) (hs1 : s ≠ 1)
    (ht : 0 < t) (hθ : cos (θ - θ₀ x t) ≠ 0) : alignment d F θ₀ x θ s t = 0 := by
  obtain ⟨hΘ, -, hQ, -⟩ := hLimit x t ht
  obtain ⟨h₁, h₂⟩ := hQ θ s hs hs1 hθ
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  have hcos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), cos (θ - Θ ε x t) ≠ 0 :=
    ((continuous_cos.tendsto _).comp (tendsto_const_nhds.sub hΘ)).eventually_ne hθ
  filter_upwards [hcos, self_mem_nhdsWithin] with ε hε hε0
  exact (alignment_eq_mul_residual (hKinetic ε hε0) hs hs1 ht hε).symm

private theorem angularMass_residual_limit {a : ℝ} (ha : a = 1 ∨ a = -1) {x : Position}
    {s t : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) (ht : 0 < t)
    (hGCI : ∀ ε, 0 < ε → angularMass a (alignment d (f ε) (Θ ε)) (Θ ε) x s t = 0) :
    angularMass a (residual T v₀ rate F θ₀) θ₀ x s t = 0 := by
  obtain ⟨-, -, -, hM, -⟩ := hLimit x t ht
  refine tendsto_nhds_unique (hM a (by rcases ha with rfl | rfl <;> simp) s hs hs1)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε0
  have h := hGCI ε hε0
  rw [angularMass, setIntegral_congr_fun (measurableSet_halfCircle _ _) fun θ hθ =>
    alignment_eq_mul_residual (hKinetic ε hε0) hs hs1 ht
      (right_ne_zero_of_mul (ne_of_gt hθ.2)), integral_const_mul] at h
  exact ((mul_eq_zero.1 h).resolve_left (ne_of_gt hε0)).symm

private theorem orientationMoment_residual_limit {x : Position} {t : ℝ} (ht : 0 < t)
    (hGCI : ∀ ε, 0 < ε → orientationMoment d (alignment d (f ε) (Θ ε)) (Θ ε) x t = 0) :
    orientationMoment d (residual T v₀ rate F θ₀) θ₀ x t = 0 := by
  obtain ⟨-, -, -, -, hM, -⟩ := hLimit x t ht
  refine tendsto_nhds_unique hM (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε0
  have h : orientationMoment d (alignment d (f ε) (Θ ε)) (Θ ε) x t =
      ε * orientationMoment d (residual T v₀ rate (f ε) (Θ ε)) (Θ ε) x t := by
    rw [orientationMoment, orientationMoment, ← integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with s hs1 hs
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 ((countable_singular (Θ ε x t)).measure_zero volume)]
      with θ hθ _
    rw [alignment_eq_mul_residual (hKinetic ε hε0) hs hs1 ht hθ]
    ring
  rw [hGCI ε hε0] at h
  exact ((mul_eq_zero.1 h.symm).resolve_left (ne_of_gt hε0)).symm

private theorem incoming_limit (x : Position) (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    F x θ 0 t = incoming T rate F θ₀ x θ t := by
  obtain ⟨-, hF, -, -, -, hI⟩ := hLimit x t ht
  refine tendsto_nhds_unique (hF θ 0 le_rfl) ((hI θ).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε0
  exact ((hKinetic ε hε0).2.2 x θ t ht).symm

end Limit

end Proof

-- The bounds `hT` and `hv₀`, the hypotheses on `rate`, `hRegular`, `hIntegrable` and `hAxis` belong
-- to the statement; the proof does not use them.
set_option linter.unusedVariables false in
/-- **Formal age-structured hydrodynamic limit of reversing myxobacteria.** Let `d = D/ν > 0`,
`T > 0` and `v₀ > 0`, and let the nonnegative, continuous density response `rate` be bounded.
Reversal is forbidden for ages in `[0,1]` and equals `rate` of the opposing mass thereafter. For a
regular family solving the locally interacting kinetic equation and its age-zero boundary, assume a
regular limit exists, has nonzero nematic current, and permits the collision, GCI, and renewal limit
passages specified in `IsFormalLimit`, including `ε * residual (f ε) → 0`. The GCI cancellations are
the half-circle and orientation identities of Lemma 2.2. Then this limit is the two-population
generalized von Mises equilibrium, the family converges to it, and its nonnegative, finite age
densities solve all three physical-unit equations and both age-zero renewals.

This is conditional limit identification, recording the source's formal calculation rather than
asserting existence or compactness of a kinetic limit. `Regular` makes smoothness and domination
explicit; `ProjectionIntegrable` excludes divergent moments. The positive normalizations and the
nonzero coefficient denominator make the divisions defined. Directions are real local lifts of axes
modulo `π`; singular angular rays are interpreted by continuous equilibrium values. The age
equations are classical away from `s = 1`, where the refractory gate jumps, with continuity in age
and the renewal trace at zero.

Source: P. Degond, A. Manhart and H. Yu, "An age-structured continuum model for myxobacteria"
(2017), equations (2.9)–(2.10), Lemmas 2.1–2.2, Proposition 2.3, coefficients (2.16), physical-unit
equations (2.17) and renewals (2.18), https://doi.org/10.48550/arXiv.1702.06939. The source prints
the denominator of the angular GCI with `exp (1 / (d cos β))`; the statement here uses
`exp (-1 / (d cos β))`. -/
@[nolint unusedArguments]
public theorem hydrodynamicLimit (d T v₀ : ℝ) (hd : 0 < d) (hT : 0 < T)
    (hv₀ : 0 < v₀) (rate : ℝ → ℝ) (hrate : Continuous rate)
    (hratenonneg : ∀ σ, 0 ≤ σ → 0 ≤ rate σ)
    (hratebounded : ∃ L : ℝ, ∀ σ, 0 ≤ σ → rate σ ≤ L)
    (hZ : 0 < normalization d)
    (hAverage : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2), weight d θ)
    (hDenominator : average d (fun θ => gQuadrant d θ * Real.sin θ / Real.cos θ ^ 2) ≠ 0)
    (f : ℝ → Distribution) (Θ : ℝ → Direction) (F : Distribution) (θ₀ : Direction)
    (hKinetic : ∀ ε, 0 < ε → SolvesKinetic d T v₀ ε rate (f ε) (Θ ε))
    (hRegular : ∀ ε, 0 < ε → Regular d (f ε) (Θ ε))
    (hIntegrable : ∀ ε, 0 < ε → ProjectionIntegrable d T v₀ rate (f ε) (Θ ε))
    (hRegularLimit : Regular d F θ₀) (hAxis : IsNematicDirection F θ₀)
    (hIntegrableLimit : ProjectionIntegrable d T v₀ rate F θ₀)
    (hGCI : ∀ ε, 0 < ε → ∀ x t, 0 < t →
      (∀ a ∈ ({-1, 1} : Set ℝ), ∀ s, 0 < s → s ≠ 1 →
        angularMass a (alignment d (f ε) (Θ ε)) (Θ ε) x s t = 0) ∧
      orientationMoment d (alignment d (f ε) (Θ ε)) (Θ ε) x t = 0)
    (hLimit : IsFormalLimit d T v₀ rate f Θ F θ₀) :
    ∃ rhoPlus rhoMinus : Density,
      (∀ x s t, 0 ≤ s → 0 < t →
        rhoPlus x s t = angularMass 1 F θ₀ x s t ∧
        rhoMinus x s t = angularMass (-1) F θ₀ x s t) ∧
      (∀ x θ s t, 0 ≤ s → 0 < t → F x θ s t = equilibrium d rhoPlus rhoMinus θ₀ x θ s t) ∧
      (∀ x θ s t, 0 ≤ s → 0 < t →
        Tendsto (fun ε => f ε x θ s t) (𝓝[>] 0) (𝓝 (equilibrium d rhoPlus rhoMinus θ₀ x θ s t))) ∧
      SolvesHydrodynamics d T v₀ rate rhoPlus rhoMinus θ₀ := by
  have h : IsAligned d F θ₀ :=
    ⟨hd, hZ, hAverage, hRegularLimit, alignment_limit hKinetic hLimit⟩
  have hp : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hn : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hint {a : ℝ} (ha : a = 1 ∨ a = -1) (x : Position) {t : ℝ} (ht : 0 < t) :
      IntegrableOn (fun s => angularMass a F θ₀ x s t) (Ioi 0) := by
    obtain ⟨U, -, hxU, B, hB, hF⟩ := h.exists_bound x ht
    exact h.integrableOn_mass ha x ht hB fun s hs θ => (hF x hxU s hs θ).1
  have hnonneg (a : ℝ) (x : Position) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
      0 ≤ angularMass a F θ₀ x s t :=
    setIntegral_nonneg (measurableSet_halfCircle _ _) fun θ _ => hRegularLimit.1 x θ s t hs ht
  have hmass {a : ℝ} (ha : a = 1 ∨ a = -1) (x : Position) {s t : ℝ} (hs : 0 < s) (hs1 : s ≠ 1)
      (ht : 0 < t) := h.mass_equation ha x hs ht
    (angularMass_residual_limit hKinetic hLimit ha hs hs1 ht fun ε hε =>
      (hGCI ε hε x t ht).1 a (by rcases ha with rfl | rfl <;> simp) s hs hs1)
  refine ⟨angularMass 1 F θ₀, angularMass (-1) F θ₀, fun x s t _ _ => ⟨rfl, rfl⟩,
    fun x θ s t => h.eq_equilibrium x θ, fun x θ s t hs ht => ?_,
    fun x s t hs ht => ⟨hnonneg _ x hs ht, hnonneg _ x hs ht⟩,
    fun x t ht => ⟨h.continuousOn_mass hp x ht, h.continuousOn_mass hn x ht⟩,
    fun x t ht => ⟨hint hp x ht, hint hn x ht⟩, fun x s t hs hs1 ht => ?_,
    fun x s t hs hs1 ht => ?_, fun x t ht => ?_, fun x t ht => ?_⟩
  · rw [← h.eq_equilibrium x θ hs ht]
    exact (hLimit x t ht).2.1 θ s hs
  · have hm := hmass hp x hs hs1 ht
    rw [one_mul] at hm
    exact hm
  · have hm := hmass hn x hs hs1 ht
    rw [neg_one_mul, ← sub_eq_add_neg, neg_neg] at hm
    exact hm
  · exact h.orientation_equation hDenominator hIntegrableLimit x ht
      (orientationMoment_residual_limit hKinetic hLimit ht fun ε hε => (hGCI ε hε x t ht).2)
  · have h₁ := h.renewal hp x ht (incoming_limit hKinetic hLimit x · ht)
    have h₂ := h.renewal hn x ht (incoming_limit hKinetic hLimit x · ht)
    rw [neg_neg] at h₂
    exact ⟨h₁, h₂⟩

end WantedExt.Biology.ReversingMyxobacteriaWanted
