/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MathlibExt.Analysis.PDE.PoissonDirichlet
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Wave-pinning model of GTPase polarization

This module defines the wave-pinning model of the active and inactive forms $u, v \ge 0$ of a
GTPase on a set $\Omega \subseteq \mathbb{R}^d$, with reaction rate $f(u, v) = A(u)\,v - \eta u$,
$A(u) = k + \gamma u^n/(1 + u^n)$, zero-flux boundary conditions in weak form, and its
non-conservative extension with degradation rate $\theta$ and synthesis rate $\alpha$, and proves
`wave_pinning_model`:

* for a weak solution of the wave-pinning model on a bounded measurable set $\Omega$, the total
  amount $w(t) = \int_\Omega (u + v)\,dx$ is the same at every time $t \ge 0$;
* if moreover $\Omega$ has positive volume $|\Omega|$ and the inactive field is spatially uniform
  with value $c$ at a time $t \ge 0$, then $c = (w(0) - \int_\Omega u\,dx)/|\Omega|$;
* for $k > 0$ and $\gamma \ge 0$ the reaction rate $f(u, v)$ is injective in $v$;
* for the non-conservative extension with $\theta > 0$, $k > 0$ and $\gamma \ge 0$, on a bounded
  measurable set of positive volume, spatially uniform time-independent fields $(u, v)$ form a weak
  solution exactly when $u = \alpha/\theta$ and $v = (\alpha + \eta u)/A(u)$, and for $\alpha \ge 0$
  and $\eta \ge 0$ these values are nonnegative.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal Topology ContDiff
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

namespace Domains.Biology.PatternFormation.WavePinning

/-- **Activation rate of the wave-pinning model.** For real numbers $k$ and $\gamma$, a natural
number $n$ and an active GTPase level $u \ge 0$, the rate
$A(u) = k + \gamma\, u^n / (1 + u^n)$ of activation combines basal activation $k$ with Hill-type
positive feedback of strength $\gamma$ and order $n$; its denominator is at least $1$. The page
takes $k > 0$, $\gamma > 0$ and $n \ge 2$; the definition does not require them.

The order $n$ is taken to be a natural number, a choice introduced here.

Source: as defined on the repository page [Wave-pinning model of GTPase
polarization](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/pattern-formation/wave-pinning-and-local-perturbation-analysis/wave-pinning-model-of-gtpase-polarization.md),
which credits [Y. Liu, E. G. Rens, L. Edelstein-Keshet, *Spots, stripes, and spiral waves in models
for static and motile cells: GTPase patterns in cells* (Section 2.1, Equations (1) and (3),
Section 3 (elimination of $v$ in the reduced system), Section 4.3 Equation (4))][liu2021spots]
(not read; unverified). -/
noncomputable def activationRate (k γ : ℝ) (n : ℕ) (u : ℝ≥0) : ℝ :=
  k + γ * (u : ℝ) ^ n / (1 + (u : ℝ) ^ n)

/-- **Reaction rate of the wave-pinning model.** For real numbers $k$, $\gamma$ and $\eta$, a
natural number $n$, an active GTPase level $u \ge 0$ and an inactive level $v$, the net activation
rate $f(u, v) = A(u)\,v - \eta u$, where $A(u) = k + \gamma\, u^n / (1 + u^n)$ is the activation
rate and $\eta$ the inactivation rate. The page takes $k, \gamma, \eta > 0$, $n \ge 2$ and
$v \ge 0$; the definition does not require them.

The order $n$ is taken to be a natural number, a choice introduced here.

Source: as defined on the repository page [Wave-pinning model of GTPase
polarization](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/pattern-formation/wave-pinning-and-local-perturbation-analysis/wave-pinning-model-of-gtpase-polarization.md),
which credits [Y. Liu, E. G. Rens, L. Edelstein-Keshet, *Spots, stripes, and spiral waves in models
for static and motile cells: GTPase patterns in cells* (Section 2.1, Equations (1) and (3),
Section 3 (elimination of $v$ in the reduced system), Section 4.3 Equation (4))][liu2021spots]
(not read; unverified). -/
noncomputable def reaction (k γ η : ℝ) (n : ℕ) (u : ℝ≥0) (v : ℝ) : ℝ :=
  activationRate k γ n u * v - η * u

-- The zero-flux conditions are imposed as in the weak Neumann formulations on main, for example
-- `MathlibExt.Analysis.PDE.NeumannCylinder.HasNeumannLaplacian` and `IsNeumannWeakSolution` in
-- `Domains/Biology/CancerGenomics/CahnHilliardDarcySolute.lean`: the test functions,
-- `IsTestFunctionOn univ`, need not vanish on the boundary. `IsNeumannWeakSolution` in
-- `Domains/Biology/CancerGenomics/FisherKPPRadiotherapy.lean` is not reused: it is a space-time
-- formulation of one scalar equation on a finite horizon with an initial datum.
/-- **Weak solution of the wave-pinning model.** Let $d$ and $n$ be natural numbers,
$\Omega \subseteq \mathbb{R}^d$ a set, and $\delta, k, \gamma, \eta, \theta, \alpha$ real numbers;
let $A(u) = k + \gamma\, u^n/(1 + u^n)$ for $u \ge 0$ and $f(u, v) = A(u)\,v - \eta u$. Fields
$u, v : \mathbb{R} \times \mathbb{R}^d \to [0, \infty)$, the active (membrane-bound) and inactive
(cytosolic) forms of a GTPase, form a weak solution on $[0, \infty)$ of

$$\partial_t u = \delta \nabla^2 u + f(u, v) - \theta u, \qquad
\partial_t v = \nabla^2 v - f(u, v) + \alpha \quad \text{in } \Omega,$$

with $\partial_n u = \partial_n v = 0$ on the boundary of $\Omega$, if at every time $t \ge 0$:
$u(t, \cdot)$ and $v(t, \cdot)$ are differentiable at every point of $\Omega$; $u(t, \cdot)$,
$v(t, \cdot)$, their gradients and $f(u(t, \cdot), v(t, \cdot))$ are integrable on $\Omega$; and
for every smooth compactly supported $\varphi : \mathbb{R}^d \to \mathbb{R}$ the maps
$s \mapsto \int_\Omega u(s, x)\varphi(x)\,dx$ and $s \mapsto \int_\Omega v(s, x)\varphi(x)\,dx$
have derivatives within $[0, \infty)$ at $t$ equal to
$-\delta \int_\Omega \nabla u \cdot \nabla \varphi\,dx +
\int_\Omega (f(u, v) - \theta u)\varphi\,dx$ and
$-\int_\Omega \nabla v \cdot \nabla \varphi\,dx + \int_\Omega (\alpha - f(u, v))\varphi\,dx$.
With $\theta = \alpha = 0$ these are the equations of the wave-pinning model, in which $v$ has
diffusion coefficient $1$ and $u$ has diffusion coefficient $\delta$; with $\theta, \alpha > 0$ they
are its non-conservative extension, with degradation of active and synthesis of inactive GTPase.

This weak formulation, in which the test functions need not vanish on the boundary of $\Omega$,
and the order $n$ taken to be a natural number are introduced here. The definition does not
require $\Omega$ to be bounded, open or connected, its boundary to have an outward normal,
$0 < \delta \ll 1$, $k, \gamma, \eta > 0$ or $n \ge 2$.

Source: as defined on the repository page [Wave-pinning model of GTPase
polarization](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/pattern-formation/wave-pinning-and-local-perturbation-analysis/wave-pinning-model-of-gtpase-polarization.md),
which credits [Y. Liu, E. G. Rens, L. Edelstein-Keshet, *Spots, stripes, and spiral waves in models
for static and motile cells: GTPase patterns in cells* (Section 2.1, Equations (1) and (3),
Section 3 (elimination of $v$ in the reduced system), Section 4.3 Equation (4))][liu2021spots]
(not read; unverified). -/
structure IsWeakSolution {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (δ k γ η θ α : ℝ) (n : ℕ)
    (u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0) : Prop where
  /-- At every time $t \ge 0$, the active field $u(t, \cdot) : \mathbb{R}^d \to [0, \infty)$ is
  differentiable at every point of the set $\Omega \subseteq \mathbb{R}^d$. -/
  differentiableAt_active : ∀ t, 0 ≤ t → ∀ x ∈ Ω, DifferentiableAt ℝ (fun y => (u t y : ℝ)) x
  /-- At every time $t \ge 0$, the inactive field $v(t, \cdot) : \mathbb{R}^d \to [0, \infty)$ is
  differentiable at every point of the set $\Omega \subseteq \mathbb{R}^d$. -/
  differentiableAt_inactive : ∀ t, 0 ≤ t → ∀ x ∈ Ω, DifferentiableAt ℝ (fun y => (v t y : ℝ)) x
  /-- At every time $t \ge 0$, the active field $u(t, \cdot) : \mathbb{R}^d \to [0, \infty)$ is
  integrable on the set $\Omega \subseteq \mathbb{R}^d$. -/
  integrableOn_active : ∀ t, 0 ≤ t → IntegrableOn (fun x => (u t x : ℝ)) Ω
  /-- At every time $t \ge 0$, the inactive field $v(t, \cdot) : \mathbb{R}^d \to [0, \infty)$ is
  integrable on the set $\Omega \subseteq \mathbb{R}^d$. -/
  integrableOn_inactive : ∀ t, 0 ≤ t → IntegrableOn (fun x => (v t x : ℝ)) Ω
  /-- At every time $t \ge 0$, the gradient $\nabla u(t, \cdot)$ of the active field
  $u(t, \cdot) : \mathbb{R}^d \to [0, \infty)$ is integrable on the set
  $\Omega \subseteq \mathbb{R}^d$. -/
  integrableOn_gradient_active : ∀ t, 0 ≤ t → IntegrableOn (gradient fun y => (u t y : ℝ)) Ω
  /-- At every time $t \ge 0$, the gradient $\nabla v(t, \cdot)$ of the inactive field
  $v(t, \cdot) : \mathbb{R}^d \to [0, \infty)$ is integrable on the set
  $\Omega \subseteq \mathbb{R}^d$. -/
  integrableOn_gradient_inactive : ∀ t, 0 ≤ t → IntegrableOn (gradient fun y => (v t y : ℝ)) Ω
  /-- At every time $t \ge 0$, the reaction rate $f(u, v) = A(u)\,v - \eta u$, with
  $A(u) = k + \gamma\, u^n / (1 + u^n)$, at the active and inactive fields $u(t, \cdot)$ and
  $v(t, \cdot)$ is integrable on the set $\Omega \subseteq \mathbb{R}^d$. -/
  integrableOn_reaction : ∀ t, 0 ≤ t → IntegrableOn (fun x => reaction k γ η n (u t x) (v t x)) Ω
  /-- For every smooth compactly supported $\varphi : \mathbb{R}^d \to \mathbb{R}$ and every time
  $t \ge 0$, the map $s \mapsto \int_\Omega u(s, x)\varphi(x)\,dx$ of the active field $u$ over
  the set $\Omega$ has derivative within $[0, \infty)$ at $t$ equal to
  $-\delta \int_\Omega \nabla u \cdot \nabla \varphi\,dx +
  \int_\Omega (f(u, v) - \theta u)\varphi\,dx$ at time $t$, where $v$ is the inactive field,
  $\delta$ the diffusion coefficient of $u$,
  $\theta$ its degradation rate, $f(u, v) = A(u)\,v - \eta u$ and
  $A(u) = k + \gamma\, u^n / (1 + u^n)$. -/
  hasDerivWithinAt_active : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsTestFunctionOn univ φ →
    ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => ∫ x in Ω, (u s x : ℝ) * φ x)
      (-(δ * ∫ x in Ω, inner ℝ (gradient (fun y => (u t y : ℝ)) x) (gradient φ x)) +
        ∫ x in Ω, (reaction k γ η n (u t x) (v t x) - θ * u t x) * φ x) (Ici 0) t
  /-- For every smooth compactly supported $\varphi : \mathbb{R}^d \to \mathbb{R}$ and every time
  $t \ge 0$, the map $s \mapsto \int_\Omega v(s, x)\varphi(x)\,dx$ of the inactive field $v$ over
  the set $\Omega$ has derivative within $[0, \infty)$ at $t$ equal to
  $-\int_\Omega \nabla v \cdot \nabla \varphi\,dx + \int_\Omega (\alpha - f(u, v))\varphi\,dx$ at
  time $t$, where $u$ is the active field, $\alpha$ the synthesis rate of $v$,
  $f(u, v) = A(u)\,v - \eta u$ and $A(u) = k + \gamma\, u^n / (1 + u^n)$. -/
  hasDerivWithinAt_inactive : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsTestFunctionOn univ φ →
    ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => ∫ x in Ω, (v s x : ℝ) * φ x)
      (-(∫ x in Ω, inner ℝ (gradient (fun y => (v t y : ℝ)) x) (gradient φ x)) +
        ∫ x in Ω, (α - reaction k γ η n (u t x) (v t x)) * φ x) (Ici 0) t

theorem activationRate_def (k γ : ℝ) (n : ℕ) (u : ℝ≥0) :
    activationRate k γ n u = k + γ * (u : ℝ) ^ n / (1 + (u : ℝ) ^ n) := by
  simp only [activationRate]

theorem reaction_def (k γ η : ℝ) (n : ℕ) (u : ℝ≥0) (v : ℝ) :
    reaction k γ η n u v = activationRate k γ n u * v - η * u := by
  simp only [reaction]

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-! ### Test functions equal to one on a bounded set -/

-- A smooth compactly supported function that is one, with zero gradient, on a bounded set.
private theorem exists_testFunction_eq_one (hb : Bornology.IsBounded Ω) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsTestFunctionOn univ φ ∧
      ∀ x ∈ Ω, φ x = 1 ∧ gradient φ x = 0 := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin d))).mp hb
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨max r 1, max r 1 + 1, lt_max_of_lt_right one_pos, lt_add_one _⟩
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport, subset_univ _⟩, fun x hx => ⟨?_, ?_⟩⟩
  · exact b.one_of_mem_closedBall
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (le_max_left r 1) (hr hx)))
  · have hev : (b : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (le_max_left r 1) (hr hx))] with y hy
      exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    rw [hev.gradient_eq]
    exact gradient_const x 1

/-! ### Conservation of the total amount -/

variable {δ k γ η θ α : ℝ} {n : ℕ}

private theorem integral_total_eq {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (h : IsWeakSolution Ω δ k γ η 0 0 n u v) (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Ω, ((u t x : ℝ) + v t x) = ∫ x in Ω, ((u 0 x : ℝ) + v 0 x) := by
  obtain ⟨φ, hφ, hone⟩ := exists_testFunction_eq_one hb
  have hmul : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ∫ x in Ω, g x * φ x = ∫ x in Ω, g x :=
    fun g => setIntegral_congr_fun hΩ fun x hx => by simp only [(hone x hx).1, mul_one]
  have hinner : ∀ G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ∫ x in Ω, inner ℝ (G x) (gradient φ x) = 0 := fun G => by
    rw [setIntegral_congr_fun hΩ (g := fun _ => (0 : ℝ)) fun x hx => by
      simp only [(hone x hx).2, inner_zero_right]]
    exact integral_zero _ _
  let W : ℝ → ℝ := fun s => (∫ x in Ω, (u s x : ℝ)) + ∫ x in Ω, (v s x : ℝ)
  have hW : ∀ s, 0 ≤ s → W s = ∫ x in Ω, ((u s x : ℝ) + v s x) := fun s hs =>
    (integral_add (h.integrableOn_active s hs) (h.integrableOn_inactive s hs)).symm
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt W 0 (Ici 0) s := fun s hs => by
    have h1 := h.hasDerivWithinAt_active φ hφ s hs
    have h2 := h.hasDerivWithinAt_inactive φ hφ s hs
    simp only [hinner, hmul, mul_zero, neg_zero, zero_add] at h1 h2
    simp only [zero_mul, sub_zero, zero_sub, integral_neg] at h1 h2
    convert h1.add h2 using 1
    ring
  have hcont : ContinuousOn W (Icc 0 t) := fun s hs =>
    (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hc := constant_of_has_deriv_right_zero hcont
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩
  rw [← hW t ht, ← hW 0 le_rfl, hc]

/-! ### Spatially uniform fields -/

private theorem activationRate_pos (hk : 0 < k) (hγ : 0 ≤ γ) (u : ℝ≥0) :
    0 < activationRate k γ n u := by
  rw [activationRate_def]
  have : 0 ≤ γ * (u : ℝ) ^ n / (1 + (u : ℝ) ^ n) := by positivity
  linarith

-- Constant fields solve the weak formulation exactly when both reaction terms vanish.
private theorem isWeakSolution_const_iff (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (hpos : 0 < volume Ω) (u₀ v₀ : ℝ≥0) :
    IsWeakSolution Ω δ k γ η θ α n (fun _ _ => u₀) (fun _ _ => v₀) ↔
      reaction k γ η n u₀ v₀ - θ * u₀ = 0 ∧ α - reaction k γ η n u₀ v₀ = 0 := by
  have hfin : volume Ω ≠ ⊤ := hb.measure_lt_top.ne
  have hgrad : ∀ c : ℝ, (gradient fun _ : EuclideanSpace ℝ (Fin d) => c) = fun _ => 0 :=
    fun c => funext fun x => gradient_const x c
  obtain ⟨φ, hφ, hone⟩ := exists_testFunction_eq_one hb
  have hmul : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ∫ x in Ω, g x * φ x = ∫ x in Ω, g x :=
    fun g => setIntegral_congr_fun hΩ fun x hx => by simp only [(hone x hx).1, mul_one]
  constructor
  · intro h
    have key : ∀ (c : ℝ) (D : ℝ), HasDerivWithinAt (fun _ : ℝ => ∫ x in Ω, c * φ x) D (Ici 0) 0 →
        D = 0 := fun c D hD =>
      (uniqueDiffWithinAt_Ici 0).eq_deriv _ hD (hasDerivWithinAt_const _ _ _)
    have h1 := key _ _ (h.hasDerivWithinAt_active φ hφ 0 le_rfl)
    have h2 := key _ _ (h.hasDerivWithinAt_inactive φ hφ 0 le_rfl)
    simp only [hgrad, inner_zero_left, integral_zero, mul_zero, neg_zero, zero_add,
      hmul, setIntegral_const, smul_eq_mul] at h1 h2
    have hv : volume.real Ω ≠ 0 := (ENNReal.toReal_pos hpos.ne' hb.measure_lt_top.ne).ne'
    exact ⟨by simpa [hv] using h1, by simpa [hv] using h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun _ _ _ _ => differentiableAt_const _, fun _ _ _ _ => differentiableAt_const _,
      fun _ _ => integrableOn_const hfin, fun _ _ => integrableOn_const hfin,
      fun _ _ => by rw [hgrad]; exact integrableOn_zero,
      fun _ _ => by rw [hgrad]; exact integrableOn_zero,
      fun _ _ => integrableOn_const hfin, fun φ _ t _ => ?_, fun φ _ t _ => ?_⟩
    · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (∫ x in Ω, (u₀ : ℝ) * φ x) using 1
      simp only [hgrad, inner_zero_left, integral_zero, mul_zero, neg_zero, zero_add, h1,
        zero_mul]
    · convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (∫ x in Ω, (v₀ : ℝ) * φ x) using 1
      simp only [hgrad, inner_zero_left, integral_zero, neg_zero, zero_add, h2, zero_mul]

/-! ### The model -/

/-- **Wave-pinning model of GTPase polarization.** Let $d$ and $n$ be natural numbers,
$\Omega \subseteq \mathbb{R}^d$ a bounded measurable set with volume $|\Omega|$, and
$\delta, k, \gamma, \eta, \theta, \alpha$ real numbers; let $A(u) = k + \gamma\, u^n / (1 + u^n)$
for $u \ge 0$ and $f(u, v) = A(u)\,v - \eta u$. Call nonnegative fields
$u, v : \mathbb{R} \times \mathbb{R}^d \to [0, \infty)$ a weak solution when they solve
$\partial_t u = \delta \nabla^2 u + f(u, v) - \theta u$ and
$\partial_t v = \nabla^2 v - f(u, v) + \alpha$ on $\Omega$ for times $t \ge 0$, with
$\partial_n u = \partial_n v = 0$ on the boundary of $\Omega$, in weak form: at every time $t \ge 0$
the fields are differentiable at every point of $\Omega$, the fields, their gradients and $f(u, v)$
are integrable on $\Omega$, and for every smooth compactly supported
$\varphi : \mathbb{R}^d \to \mathbb{R}$ the derivatives in $t$ of $\int_\Omega u \varphi\,dx$ and
$\int_\Omega v \varphi\,dx$ are $-\delta \int_\Omega \nabla u \cdot \nabla \varphi\,dx +
\int_\Omega (f(u, v) - \theta u)\varphi\,dx$ and
$-\int_\Omega \nabla v \cdot \nabla \varphi\,dx + \int_\Omega (\alpha - f(u, v))\varphi\,dx$. The
wave-pinning model is the case $\theta = \alpha = 0$, and its non-conservative extension the
case of a degradation rate $\theta$ and a synthesis rate $\alpha$. Then:

1. for every weak solution $(u, v)$ of the wave-pinning model, the total amount
   $w(t) = \int_\Omega (u(t, x) + v(t, x))\,dx$ satisfies $w(t) = w(0)$ for every $t \ge 0$;
2. if moreover $|\Omega| > 0$ and, at a time $t \ge 0$, the inactive field is spatially uniform,
   $v(t, x) = c$ for every $x \in \Omega$, then $c = (w(0) - \int_\Omega u(t, x)\,dx)/|\Omega|$;
3. if $k > 0$ and $\gamma \ge 0$, then for every $u \ge 0$ the reaction rate $v \mapsto f(u, v)$ is
   injective, so two inactive levels give the same local reaction rate only if they are equal;
4. if $k > 0$, $\gamma \ge 0$, $\theta > 0$ and $|\Omega| > 0$, then for $u_*, v_* \ge 0$ the
   spatially uniform, time-independent fields $u = u_*$ and $v = v_*$ form a weak solution of the
   non-conservative extension exactly when $u_* = \alpha/\theta$ and
   $v_* = (\alpha + \eta u_*)/A(u_*)$, and if also $\alpha \ge 0$ and $\eta \ge 0$, such a
   homogeneous equilibrium exists.

The theorem does not require $\Omega$ to be open or connected, its boundary to have an outward
normal, $0 < \delta \ll 1$, $k > 0$ and $\gamma > 0$ in items 1 and 2, $\gamma > 0$ in items 3
and 4 (where $\gamma \ge 0$ suffices), $\eta > 0$ (item 4 uses $\eta \ge 0$ only for the existence
of the equilibrium), or $n \ge 2$. The order $n$ is taken to be a natural number, a choice
introduced here.

Source: items 1, 2 and 4 as stated on the repository page [Wave-pinning model of GTPase
polarization](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/pattern-formation/wave-pinning-and-local-perturbation-analysis/wave-pinning-model-of-gtpase-polarization.md),
there for the model's equations and read here for weak solutions; item 3 derived here from the
page's remark that two inactive fields with the same integral can give different local reaction
rates. The page credits [Y. Liu, E. G. Rens, L. Edelstein-Keshet, *Spots, stripes, and spiral waves
in models for static and motile cells: GTPase patterns in cells* (Section 2.1, Equations (1) and
(3), Section 3 (elimination of $v$ in the reduced system), Section 4.3 Equation
(4))][liu2021spots] (not read; unverified). -/
theorem wave_pinning_model (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) :
    (∀ u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0, IsWeakSolution Ω δ k γ η 0 0 n u v →
      ∀ t, 0 ≤ t → ∫ x in Ω, ((u t x : ℝ) + v t x) = ∫ x in Ω, ((u 0 x : ℝ) + v 0 x)) ∧
    (0 < volume Ω → ∀ u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0,
      IsWeakSolution Ω δ k γ η 0 0 n u v → ∀ t, 0 ≤ t → ∀ c : ℝ, (∀ x ∈ Ω, (v t x : ℝ) = c) →
        c = ((∫ x in Ω, ((u 0 x : ℝ) + v 0 x)) - ∫ x in Ω, (u t x : ℝ)) / volume.real Ω) ∧
    (0 < k → 0 ≤ γ → ∀ u : ℝ≥0, Function.Injective (reaction k γ η n u)) ∧
    (0 < k → 0 ≤ γ → 0 < θ → 0 < volume Ω →
      (∀ u₀ v₀ : ℝ≥0, IsWeakSolution Ω δ k γ η θ α n (fun _ _ => u₀) (fun _ _ => v₀) ↔
        (u₀ : ℝ) = α / θ ∧ (v₀ : ℝ) = (α + η * u₀) / activationRate k γ n u₀) ∧
      (0 ≤ α → 0 ≤ η →
        ∃ u₀ v₀ : ℝ≥0, IsWeakSolution Ω δ k γ η θ α n (fun _ _ => u₀) (fun _ _ => v₀))) := by
  have hcons := fun (u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0)
    (h : IsWeakSolution Ω δ k γ η 0 0 n u v) (t : ℝ) (ht : 0 ≤ t) =>
    integral_total_eq h hΩ hb ht
  refine ⟨hcons, ?_, ?_, ?_⟩
  · intro hpos u v h t ht c hc
    have hv : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hb.measure_lt_top.ne
    have e := hcons u v h t ht
    rw [integral_add (h.integrableOn_active t ht) (h.integrableOn_inactive t ht),
      setIntegral_congr_fun hΩ (g := fun _ => c) hc, setIntegral_const, smul_eq_mul] at e
    field_simp
    linarith
  · intro hk hγ u v₁ v₂ hv
    have hA := activationRate_pos (n := n) hk hγ u
    simp only [reaction_def] at hv
    have : activationRate k γ n u * (v₁ - v₂) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hA.ne')
  · intro hk hγ hθ hpos
    have hiff : ∀ u₀ v₀ : ℝ≥0, IsWeakSolution Ω δ k γ η θ α n (fun _ _ => u₀) (fun _ _ => v₀) ↔
        (u₀ : ℝ) = α / θ ∧ (v₀ : ℝ) = (α + η * u₀) / activationRate k γ n u₀ := by
      intro u₀ v₀
      have hA := activationRate_pos (n := n) hk hγ u₀
      rw [isWeakSolution_const_iff hΩ hb hpos, reaction_def]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by field_simp; linarith, ?_⟩
        field_simp
        linarith
      · rintro ⟨h1, h2⟩
        have hu : θ * (u₀ : ℝ) = α := by rw [h1]; field_simp
        have hv : activationRate k γ n u₀ * (v₀ : ℝ) = α + η * u₀ := by rw [h2]; field_simp
        constructor <;> linarith
    refine ⟨hiff, fun hα hη => ?_⟩
    let u₀ : ℝ≥0 := ⟨α / θ, div_nonneg hα hθ.le⟩
    have hA := activationRate_pos (n := n) hk hγ u₀
    let v₀ : ℝ≥0 := ⟨(α + η * u₀) / activationRate k γ n u₀,
      div_nonneg (add_nonneg hα (mul_nonneg hη u₀.2)) hA.le⟩
    exact ⟨u₀, v₀, (hiff u₀ v₀).mpr ⟨rfl, rfl⟩⟩

end Domains.Biology.PatternFormation.WavePinning
