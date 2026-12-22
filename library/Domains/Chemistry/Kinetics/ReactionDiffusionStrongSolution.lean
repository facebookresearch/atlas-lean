/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
public import MathlibExt.Geometry.Euclidean.HypersurfaceCurvature
public import MathlibExt.Geometry.Manifold.Riemannian.Laplacian

/-!
# Strong solutions of reaction-diffusion systems with homogeneous Neumann conditions

The predicate `IsStrongSolution` that a vector of functions is a strong solution, on a time
interval $(0, T)$ with $T \in [0, \infty]$, of a reaction-diffusion system on an open set with
boundary of class $C^2$, with homogeneous Neumann boundary conditions and given initial data.
-/

public section

namespace Domains.Chemistry.Kinetics.ReactionDiffusion

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace Gradient Manifold NNReal ENNReal
open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis (HasBoundaryOfClass)

/-- **Strong solutions of a reaction-diffusion system with homogeneous Neumann conditions.** Let
$n, m \in \mathbb{N}$, let $\Omega \subseteq \mathbb{R}^n$, let $d_1, \dots, d_m \in \mathbb{R}$,
let $f = (f_1, \dots, f_m) : \mathbb{R}^m \to \mathbb{R}^m$, let
$u_{1,0}, \dots, u_{m,0} : \mathbb{R}^n \to \mathbb{R}$, let $T \in [0, \infty]$, and
let $u = (u_1, \dots, u_m)$ with $u_i : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$, where
$u_i(t, x)$ is the value at time $t$ and point $x$. Then $u$ is a strong solution on $(0, T)$ of
the system

$$
\begin{aligned}
\partial_t u_i - d_i\,\Delta u_i &= f_i(u) && \text{in } (0, T) \times \Omega,\\
\nabla u_i \cdot \nu &= 0 && \text{on } (0, T) \times \partial\Omega,\\
u_i(0, x) &= u_{i,0}(x) && \text{for } x \in \Omega,
\end{aligned}
$$

for $i = 1, \dots, m$, with $\nu$ the unit outward normal of $\partial\Omega$, when the following
hold. First, $\Omega$ is open and its boundary is of class $C^2$: near each boundary point,
$\Omega$ is one side of the graph of a $C^2$ function over a hyperplane. Second, for every $i$,
where $T = \infty$ is allowed and then $[0, T)$ is $[0, \infty)$:

* for every real exponent $p$ with $p \ge 1$ and $p > n$ (for $n \ge 1$, $p > n$ already gives
  $p \ge 1$), the map $t \mapsto u_i(t, \cdot)$ from $[0, T)$ into $L^p(\Omega)$, for Lebesgue
  measure on $\Omega$, is continuous: some continuous map $U$ from $[0, T)$, with the topology of
  $\mathbb{R}$, into $L^p(\Omega)$ has $U(t)$ equal to $u_i(t, \cdot)$ almost everywhere on
  $\Omega$ for every $t \in [0, T)$;
* for every real $\tau$ with $0 < \tau < T$, $u_i$ is essentially bounded on
  $(0, \tau) \times \Omega$: some $C \in \mathbb{R}$ has $|u_i(t, x)| \le C$ for almost every
  $(x, t) \in \Omega \times (0, \tau)$, for Lebesgue measure;
* the map $(t, x) \mapsto u_i(t, x)$ is twice continuously differentiable on
  $(0, T) \times \Omega$;
* for every $t \in (0, T)$ and $x \in \Omega$,
  $\partial_t u_i(t, x) - d_i\,\Delta u_i(t, x) = f_i(u_1(t, x), \dots, u_m(t, x))$, where
  $\partial_t u_i(t, x)$ is the derivative of $s \mapsto u_i(s, x)$ at $t$ and $\Delta u_i(t, x)$ is
  the Laplacian of $u_i(t, \cdot)$ at $x$ for the standard metric of $\mathbb{R}^n$: the sum, over
  the vectors $e$ of the orthonormal basis of $\mathbb{R}^n$ used to define the Laplacian, of the
  derivative at $x$ in the direction $e$ of $y \mapsto D_y u_i(t, y)(e)$; here and below a
  derivative that does not exist is taken to be $0$;
* for every $t \in (0, T)$ and every boundary point $x \in \partial\Omega$, the gradient
  $\nabla_y u_i(t, y)$ converges to some vector $L \in \mathbb{R}^n$ as $y \to x$ within $\Omega$,
  and $L \cdot \nabla\rho(x) = 0$ for every local defining function $\rho$ of $\partial\Omega$ at
  $x$, that is, every $\rho : \mathbb{R}^n \to \mathbb{R}$ with $\rho(x) = 0$ that is of class $C^2$
  at $x$, has nonzero differential at $x$ and vanishes, near $x$, exactly on $\partial\Omega$;
* $u_i(0, x) = u_{i,0}(x)$ for every $x \in \Omega$.

Reading $\nabla u_i$ on $\partial\Omega$ as the limit of $\nabla u_i$ from inside $\Omega$,
stating the Neumann relation as orthogonality to the gradients of the local defining functions of
$\partial\Omega$, taking the exponents $p$ to be real numbers, and defining $u_i$ on all of
$\mathbb{R} \times \mathbb{R}^n$ and $u_{i,0}$ on all of $\mathbb{R}^n$ are introduced here. The
definition does not require the page's assumptions $n \ge 1$, $m \ge 1$, $d_i > 0$ and $T > 0$,
nor its assumption that $\Omega$ is bounded, connected and nonempty with a boundary of class $C^k$
for every $k$.

Source: as defined on the repository page [Strong solutions of a reaction-diffusion system with
homogeneous Neumann conditions](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Chemistry/chemical-kinetics/reaction-diffusion-and-flame-fronts/reaction-diffusion-systems/strong-solutions-of-neumann-reaction-diffusion-systems.md),
which credits [J. Morgan and B. Q. Tang, *Boundedness for reaction-diffusion systems with Lyapunov
functions and intermediate sum conditions* (system (1), p. 3106, and Definition 2.1,
p. 3111)][morgan2020boundedness] (not read; unverified). -/
def IsStrongSolution {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (d : Fin m → ℝ)
    (f : (Fin m → ℝ) → Fin m → ℝ) (u₀ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (T : ℝ≥0∞)
    (u : Fin m → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  HasBoundaryOfClass 2 Ω ∧
    ∀ i,
      (∀ (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], (n : ℝ≥0) < p →
        ∃ U : {t : ℝ // 0 ≤ t ∧ ENNReal.ofReal t < T} → Lp ℝ p (volume.restrict Ω),
          Continuous U ∧ ∀ t, U t =ᵐ[volume.restrict Ω] u i t.1) ∧
      (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < T →
        ∃ C : ℝ, ∀ᵐ z ∂(volume.restrict (Ω ×ˢ Ioo 0 τ)), |u i z.2 z.1| ≤ C) ∧
      ContDiffOn ℝ 2 (fun z : ℝ × EuclideanSpace ℝ (Fin n) => u i z.1 z.2)
        ({t : ℝ | 0 < t ∧ ENNReal.ofReal t < T} ×ˢ Ω) ∧
      (∀ t : ℝ, 0 < t → ENNReal.ofReal t < T → ∀ x ∈ Ω,
        deriv (fun s => u i s x) t -
            d i * Manifold.laplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (u i t) x =
          f (fun j => u j t x) i) ∧
      (∀ t : ℝ, 0 < t → ENNReal.ofReal t < T → ∀ x ∈ frontier Ω,
        ∃ L : EuclideanSpace ℝ (Fin n), Tendsto (fun y => ∇ (u i t) y) (𝓝[Ω] x) (𝓝 L) ∧
          ∀ ρ : EuclideanSpace ℝ (Fin n) → ℝ,
            EuclideanGeometry.IsLocalDefiningFunction (frontier Ω) ρ x → ⟪L, ∇ ρ x⟫ = 0) ∧
      ∀ x ∈ Ω, u i 0 x = u₀ i x

-- The clauses of `IsStrongSolution`, for use outside this module.
theorem isStrongSolution_iff {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin m → ℝ}
    {f : (Fin m → ℝ) → Fin m → ℝ} {u₀ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {T : ℝ≥0∞}
    {u : Fin m → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStrongSolution Ω d f u₀ T u ↔
      HasBoundaryOfClass 2 Ω ∧
        ∀ i,
          (∀ (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], (n : ℝ≥0) < p →
            ∃ U : {t : ℝ // 0 ≤ t ∧ ENNReal.ofReal t < T} → Lp ℝ p (volume.restrict Ω),
              Continuous U ∧ ∀ t, U t =ᵐ[volume.restrict Ω] u i t.1) ∧
          (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < T →
            ∃ C : ℝ, ∀ᵐ z ∂(volume.restrict (Ω ×ˢ Ioo 0 τ)), |u i z.2 z.1| ≤ C) ∧
          ContDiffOn ℝ 2 (fun z : ℝ × EuclideanSpace ℝ (Fin n) => u i z.1 z.2)
            ({t : ℝ | 0 < t ∧ ENNReal.ofReal t < T} ×ˢ Ω) ∧
          (∀ t : ℝ, 0 < t → ENNReal.ofReal t < T → ∀ x ∈ Ω,
            deriv (fun s => u i s x) t -
                d i * Manifold.laplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (u i t) x =
              f (fun j => u j t x) i) ∧
          (∀ t : ℝ, 0 < t → ENNReal.ofReal t < T → ∀ x ∈ frontier Ω,
            ∃ L : EuclideanSpace ℝ (Fin n), Tendsto (fun y => ∇ (u i t) y) (𝓝[Ω] x) (𝓝 L) ∧
              ∀ ρ : EuclideanSpace ℝ (Fin n) → ℝ,
                EuclideanGeometry.IsLocalDefiningFunction (frontier Ω) ρ x → ⟪L, ∇ ρ x⟫ = 0) ∧
          ∀ x ∈ Ω, u i 0 x = u₀ i x :=
  Iff.rfl

end Domains.Chemistry.Kinetics.ReactionDiffusion
