/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.NeumannCylinder
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# The weak-kernel memory model is a Keller-Segel system

Wang and Salmaniw study movement driven by a remembered density: on a smooth
bounded domain `Ω` the population `u` obeys
`∂ₜu = d₁ Δu + d₂ ∇·(u ∇v) + f(u)` with Neumann conditions, where the
perceived density `v` is the space-time convolution of the past of `u` with
the Neumann heat kernel of diffusivity `d₃` and the weak temporal kernel
`G_w(t) = τ⁻¹ e^{-t/τ}`. Their Lemma A.1, quoted from Q. Shi, J. Shi and H. Wang, is
the linear chain trick for a space-time kernel: differentiating `v` in time
turns the convolution into `∂ₜv = d₃ Δv + τ⁻¹ (u - v)`, so the memory model
is the Keller-Segel-type system

`∂ₜu = d₁ Δu + d₂ ∇·(u ∇v) + f(u)`, `∂ₜv = d₃ Δv + τ⁻¹ (u - v)`,

and conversely a solution of the system on all of `ℝ` gives a solution of the
memory model whose history is its own past, steady states and periodic
solutions corresponding.

The repository's `MathlibExt.Analysis.PDE.NeumannCylinder` carries the
Neumann data this needs: `IsSmoothBoundedDomain`, the weak Neumann Laplacian
`HasNeumannLaplacian` on a space-time cylinder and the weak time derivative
with an initial value `HasWeakTimeDerivInitial`. The Neumann heat propagator
itself is not in the repository. `IsNeumannHeatPropagator` collects the
properties of it that the source's computation uses and that pin it down
everywhere on `Ω` for `t > 0`: linearity, the semigroup law, `L^∞` contractivity, strong
continuity at `0⁺` on continuous data, continuity in space away from the
initial time, convergence to the datum in mean square as `t → 0⁺`, and — away
from the initial time, where the Neumann semigroup is smoothing — solving the
Neumann heat equation in the weak sense of that module. The equation is not
asked at `t = 0`, where a datum merely in `L²(Ω)` has no Laplacian.
`exists_neumannHeatPropagator` is the existence statement for a smooth
bounded domain, so the statements below are not about an empty class of
data.

`SolvesPerceivedEquation` is the second equation of the system, in the weak
Neumann form on every time window, and `IsPerceivedDensity` is the page's
convolution. The movement equation for `u` is the same on both sides of the
equivalence and is untouched by the lemma, so it does not appear.

Sources: Hao Wang and Yurij Salmaniw, "Open problems in PDE models for
knowledge-based animal movement via nonlocal perception and cognitive
mapping", Journal of Mathematical Biology 86 (2023), article 71,
https://doi.org/10.1007/s00285-023-01905-9, Section 2.3.2 with Equations
(2.26) to (2.28) and Appendix A, Lemma A.1; the lemma is quoted from
Qingyan Shi, Junping Shi and Hao Wang, "Spatial movement with distributed
memory", Journal of Mathematical Biology 82 (2021), article 33, Lemma 2.1,
https://doi.org/10.1007/s00285-021-01588-0.
-/

namespace WantedExt.Biology.PopulationDynamics.WeakKernelMemoryWanted

open Filter Topology MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {n : ℕ}

/-- The **Neumann heat propagator** of diffusivity `d₃` on `Ω`: `S 0` is the
identity, each `S t` is linear and a contraction for the supremum norm on
`Ω`, `S` has the semigroup law, `S t h` tends to `h` as `t → 0⁺` at every
interior point for data continuous up to the boundary, and, for `L²` data,
the space-time function `(x, t) ↦ S (t₀ + t) h x` has, for every `t₀ > 0`, a
weak Neumann Laplacian on every cylinder and weak time derivative `d₃` times
it, with initial value `S t₀ h`; moreover `S t h → h` in mean square as
`t → 0⁺`, and `S t h` is continuous on `Ω` for `t > 0`. These determine
`S t h` on `Ω` for `t > 0` and `L²` data. -/
structure IsNeumannHeatPropagator (Ω : Set (E n)) (d₃ : ℝ)
    (S : ℝ → (E n → ℝ) → E n → ℝ) : Prop where
  /-- The propagator starts at the datum. -/
  start : ∀ h, S 0 h = h
  /-- Each `S t` is linear in the datum. -/
  linear : ∀ (a b : ℝ) (h k : E n → ℝ) (t : ℝ),
    S t (fun x => a * h x + b * k x) = fun x => a * S t h x + b * S t k x
  /-- Each `S t` is a contraction for the supremum norm on `Ω`. -/
  contractive : ∀ (h : E n → ℝ) (M : ℝ), (∀ y ∈ Ω, |h y| ≤ M) →
    ∀ t ≥ (0 : ℝ), ∀ x ∈ Ω, |S t h x| ≤ M
  /-- The semigroup law. -/
  semigroup : ∀ (h : E n → ℝ), ∀ t ≥ (0 : ℝ), ∀ s ≥ (0 : ℝ), S (t + s) h = S t (S s h)
  /-- Strong continuity at `0⁺` on data continuous up to the boundary. -/
  continuous_zero : ∀ h : E n → ℝ, ContinuousOn h (closure Ω) → ∀ x ∈ Ω,
    Tendsto (fun t => S t h x) (𝓝[>] (0 : ℝ)) (𝓝 (h x))
  /-- Away from the initial time, `(x, t) ↦ S t h x` solves the Neumann heat
  equation in the weak sense of `NeumannCylinder`, started from `S t₀ h`. -/
  heat : ∀ h : E n → ℝ, MemLp h 2 (volume.restrict Ω) → ∀ t₀ > (0 : ℝ),
    ∀ T > (0 : ℝ), ∃ (DS : Fin n → E n × ℝ → ℝ) (L : E n × ℝ → ℝ),
      HasNeumannLaplacian Ω T (fun z => S (t₀ + z.2) h z.1) DS L ∧
        HasWeakTimeDerivInitial Ω T (fun z => S (t₀ + z.2) h z.1)
          (fun z => d₃ * L z) (S t₀ h)
  /-- The propagator is continuous at the initial time in the mean square,
  which with the previous field pins it down almost everywhere. -/
  continuous_mean_square : ∀ h : E n → ℝ, MemLp h 2 (volume.restrict Ω) →
    Tendsto (fun t => ∫ x in Ω, (S t h x - h x) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0)
  /-- Away from the initial time the propagated datum is continuous in space,
  so that the convolution below can be read pointwise. -/
  continuous_space : ∀ h : E n → ℝ, MemLp h 2 (volume.restrict Ω) →
    ∀ t > (0 : ℝ), ContinuousOn (S t h) Ω

/-- **The Neumann heat propagator exists** on a smooth bounded domain, for
every positive diffusivity. The Neumann realization of the Laplacian in
`C(Ω̄)`, with domain `{φ ∈ ⋂_{p≥1} W^{2,p}(Ω) : Δφ ∈ C(Ω̄), ∂φ/∂ν = 0}`, is a
sectorial operator, so it generates an analytic semigroup, which is smoothing
away from `t = 0` and strongly continuous on `C(Ω̄)` because its domain is
dense; the `L²` realization is sectorial in the same way. The repository does
not carry the construction, so it is stated here and the statements below
rest on it.

The cited source does not settle the contraction for the supremum norm, the
consistency of the `L²` and `C(Ω̄)` realizations, the smoothing from `L²(Ω)`
into `C(Ω)`, or the extension of `S` to arbitrary functions, which is a
routine linear, contractive extension.

Sources: H. B. Stewart, "Generation of analytic semigroups by strongly
elliptic operators under general boundary conditions", Transactions of the
American Mathematical Society 259 (1980), 299-310, for the realization in
`C(Ω̄)`, and S. Agmon, "On the eigenfunctions and on the eigenvalues of
general elliptic boundary value problems", Communications on Pure and
Applied Mathematics 15 (1962), 119-147, for the realization in `Lᵖ(Ω)`; both
read in A. Lunardi, "Linear and nonlinear diffusion problems" (Cortona
lecture notes, 2004), Theorem 2.5.2(iii) and Theorem 2.5.1(iii) respectively,
whose boundary operator `Bu = b₀u + ∑ᵢ bᵢ Dᵢu` under the transversality
condition covers `∂/∂ν`, with Section 7.2.2, which applies the first to the
Neumann Laplacian in `C(Ω̄)`. -/
theorem_wanted exists_neumannHeatPropagator (Ω : Set (E n))
    (hΩ : IsSmoothBoundedDomain Ω) (d₃ : ℝ) (hd : 0 < d₃) :
    ∃ S : ℝ → (E n → ℝ) → E n → ℝ, IsNeumannHeatPropagator Ω d₃ S

/-- The **perceived density** of the weak-kernel memory model: the
convolution of the past of `u` with the Neumann heat kernel and the weak
temporal kernel `τ⁻¹ e^{-t/τ}`, written through the propagator `S`. -/
def IsPerceivedDensity (Ω : Set (E n)) (τ : ℝ) (S : ℝ → (E n → ℝ) → E n → ℝ)
    (u v : E n × ℝ → ℝ) : Prop :=
  ∀ t : ℝ, ∀ x ∈ Ω,
    v (x, t) = ∫ s in Iic t, τ⁻¹ * Real.exp (-(t - s) / τ) * S (t - s) (fun y => u (y, s)) x

/-- The **second equation of the Keller-Segel-type system**,
`∂ₜv = d₃ Δv + τ⁻¹ (u - v)` with Neumann boundary conditions, in the weak
form of `NeumannCylinder` on every time window `(a, a + T)`, the initial
value of the window being `v(·, a)`. -/
def SolvesPerceivedEquation (Ω : Set (E n)) (d₃ τ : ℝ) (u v : E n × ℝ → ℝ) : Prop :=
  ∀ (a : ℝ), ∀ T > (0 : ℝ),
    ∃ (Dv : Fin n → E n × ℝ → ℝ) (L : E n × ℝ → ℝ),
      HasNeumannLaplacian Ω T (fun z => v (z.1, z.2 + a)) Dv L ∧
        HasWeakTimeDerivInitial Ω T (fun z => v (z.1, z.2 + a))
          (fun z => d₃ * L z + τ⁻¹ * (u (z.1, z.2 + a) - v (z.1, z.2 + a)))
          (fun x => v (x, a))

/-- The regularity the source's computation needs of the density: continuous
and bounded on the closed cylinder `Ω̄ × ℝ`, and square-integrable on `Ω` at
every time. -/
def IsAdmissibleDensity (Ω : Set (E n)) (u : E n × ℝ → ℝ) : Prop :=
  ContinuousOn u (closure Ω ×ˢ (univ : Set ℝ)) ∧
    (∃ M : ℝ, ∀ x ∈ Ω, ∀ t : ℝ, |u (x, t)| ≤ M) ∧
    ∀ t : ℝ, MemLp (fun x => u (x, t)) 2 (volume.restrict Ω)

/-- **The memory model is the Keller-Segel system** (Wang and Salmaniw,
Lemma A.1, after Q. Shi, J. Shi and H. Wang, Lemma 2.1). If the perceived density `v`
is the space-time convolution of the past of an admissible `u`, then `v`
solves `∂ₜv = d₃ Δv + τ⁻¹ (u - v)` with Neumann conditions, so `(u, v)`
solves the Keller-Segel-type system for the movement equation, which is the
same on both sides. The source derives the equation for `t > 0`; here it is
stated on every time window, which is what the convolution over the whole
past gives.

Source: H. Wang and Y. Salmaniw, "Open problems in PDE models for
knowledge-based animal movement via nonlocal perception and cognitive
mapping", J. Math. Biol. 86 (2023), article 71, Appendix A, Lemma A.1, with
Equations (2.26) to (2.28) of Section 2.3.2; the lemma is quoted from Q. Shi,
J. Shi and H. Wang, "Spatial movement with distributed memory", J. Math.
Biol. 82 (2021), article 33, Lemma 2.1. -/
theorem_wanted solvesPerceivedEquation_of_isPerceivedDensity (Ω : Set (E n))
    (hΩ : IsSmoothBoundedDomain Ω) (d₃ τ : ℝ) (hd : 0 < d₃) (hτ : 0 < τ)
    (S : ℝ → (E n → ℝ) → E n → ℝ) (hS : IsNeumannHeatPropagator Ω d₃ S)
    (u v : E n × ℝ → ℝ) (hu : IsAdmissibleDensity Ω u)
    (hv : IsPerceivedDensity Ω τ S u v) :
    SolvesPerceivedEquation Ω d₃ τ u v

/-- **The Keller-Segel system is the memory model** (Wang and Salmaniw,
Lemma A.1, after Q. Shi, J. Shi and H. Wang, Lemma 2.1). Conversely, a bounded pair
`(u, v)` solving the second equation of the system at every time has `v`
equal to the space-time convolution of the past of `u`, so `u` solves the
memory model with its own past as history; the movement equation is the same
on both sides. Boundedness, rather than decay at `-∞`, is assumed, so that
the steady states and the periodic solutions of the source are included.

Source: H. Wang and Y. Salmaniw, "Open problems in PDE models for
knowledge-based animal movement via nonlocal perception and cognitive
mapping", J. Math. Biol. 86 (2023), article 71, Appendix A, Lemma A.1, with
Equations (2.26) to (2.28) of Section 2.3.2; the lemma is quoted from Q. Shi,
J. Shi and H. Wang, "Spatial movement with distributed memory", J. Math.
Biol. 82 (2021), article 33, Lemma 2.1. -/
theorem_wanted isPerceivedDensity_of_solvesPerceivedEquation (Ω : Set (E n))
    (hΩ : IsSmoothBoundedDomain Ω) (d₃ τ : ℝ) (hd : 0 < d₃) (hτ : 0 < τ)
    (S : ℝ → (E n → ℝ) → E n → ℝ) (hS : IsNeumannHeatPropagator Ω d₃ S)
    (u v : E n × ℝ → ℝ) (hu : IsAdmissibleDensity Ω u)
    (hvreg : IsAdmissibleDensity Ω v)
    (hv : SolvesPerceivedEquation Ω d₃ τ u v) :
    IsPerceivedDensity Ω τ S u v

/-- **Steady states correspond** (Wang and Salmaniw, Lemma A.1). A pair that
does not change in time solves the second equation of the Keller-Segel-type
system exactly when `v₀` is the perceived density of the constant past of
`u₀`, which is the resolvent identity
`v₀ = ∫₀^∞ τ⁻¹ e^{-r/τ} S(r) u₀ dr`.

Source: H. Wang and Y. Salmaniw, "Open problems in PDE models for
knowledge-based animal movement via nonlocal perception and cognitive
mapping", J. Math. Biol. 86 (2023), article 71, Appendix A, Lemma A.1 (the
correspondence of steady states and periodic solutions). -/
theorem_wanted steadyState_iff (Ω : Set (E n)) (hΩ : IsSmoothBoundedDomain Ω)
    (d₃ τ : ℝ) (hd : 0 < d₃) (hτ : 0 < τ) (S : ℝ → (E n → ℝ) → E n → ℝ)
    (hS : IsNeumannHeatPropagator Ω d₃ S) (u₀ v₀ : E n → ℝ)
    (hu : IsAdmissibleDensity Ω fun z => u₀ z.1)
    (hv : IsAdmissibleDensity Ω fun z => v₀ z.1) :
    SolvesPerceivedEquation Ω d₃ τ (fun z => u₀ z.1) (fun z => v₀ z.1) ↔
      ∀ x ∈ Ω, v₀ x = ∫ r in Ioi (0 : ℝ), τ⁻¹ * Real.exp (-r / τ) * S r u₀ x

end WantedExt.Biology.PopulationDynamics.WeakKernelMemoryWanted
