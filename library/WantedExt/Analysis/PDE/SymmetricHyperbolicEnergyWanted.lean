/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.CylinderSobolev
public import MathlibExt.Analysis.PDE.FriedrichsSymmetricHyperbolic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The L² energy estimate for symmetric hyperbolic systems

This module states, as wanted statements that are not yet proved, the $L^2$ energy estimate and
uniqueness for symmetric hyperbolic systems `∂ₜu + ∑ⱼ Aʲ(x, t) ∂_{xⱼ}u + B(x, t) u = f` on
`ℝⁿ × [0, T]`, in two classes of solutions: `C¹` solutions with compact spatial support, and
finite-energy solutions in `C¹([0, T]; L²) ∩ C([0, T]; H¹)`. Each declaration states its own
hypotheses.

## Conventions

* Symmetric hyperbolic:
  `MathlibExt.Analysis.PDE.FriedrichsSymmetricHyperbolicWanted.IsSymmetricHyperbolic`.
* Spectral norm of a matrix `M`: the operator norm of `Matrix.toEuclideanCLM M` on `ℝᵐ`.
* `C([0, T]; H¹)`: each component of `u`, time first, in
  `MathlibExt.Analysis.PDE.CylinderSobolev.MemCSobolev 1 T univ`.
* `C¹([0, T]; L²)`: an explicit time derivative `u̇` with `L²` difference quotients and continuity
  within `[0, T]`; spatial derivatives in the finite-energy equation are weak derivatives
  (`MathlibExt.Analysis.PDE.CylinderSobolev.IsWeakDerivOn`).

## Main statements

* `MathlibExt.Analysis.PDE.SymmetricHyperbolicEnergyWanted.energy_estimate` and
  `MathlibExt.Analysis.PDE.SymmetricHyperbolicEnergyWanted.energy_estimate_finiteEnergy`
  (wanted): the energy estimate in the two classes.
* `MathlibExt.Analysis.PDE.SymmetricHyperbolicEnergyWanted.eq_of_eq_at_zero` and
  `MathlibExt.Analysis.PDE.SymmetricHyperbolicEnergyWanted.ae_eq_of_ae_eq_at_zero_finiteEnergy`
  (wanted): uniqueness in the two classes.

## References

* [K. O. Friedrichs, *Symmetric hyperbolic linear differential equations* (Section 3,
  pp. 354–358) (not read; unverified)][friedrichs1954symmetric]
* [L. C. Evans, *Partial Differential Equations* (2nd ed., Section 7.3.2, pp. 422–425) (not read;
  unverified)][evans2010pde]
-/

public section

open MeasureTheory Set Filter
open scoped Topology
open MathlibExt.Analysis.PDE.FriedrichsSymmetricHyperbolicWanted (IsSymmetricHyperbolic)
open MathlibExt.Analysis.PDE.CylinderSobolev (MemCSobolev IsWeakDerivOn)

namespace MathlibExt.Analysis.PDE.SymmetricHyperbolicEnergyWanted

/-- **L² energy estimate for symmetric hyperbolic systems.** Let $n, m \in \mathbb{N}$ and
$T \in \mathbb{R}$, with $\mathbb{R}^n$ and $\mathbb{R}^m$ Euclidean, and for $j = 1, \dots, n$ let
$A^j, B : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^{m \times m}$ and
$f : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^m$. Suppose that the system
$\partial_t u + \sum_{j=1}^n A^j(x, t)\,\partial_{x_j} u + B(x, t)\,u = f(x, t)$ is symmetric
hyperbolic, so that $A^j(x, t)$ is symmetric for every $j$, every $x$ and every $t \in [0, T]$;
that every entry of every $A^j$ is $C^1$ on $\mathbb{R}^n \times [0, T]$; that the entries of $B$
are almost everywhere strongly measurable on $\mathbb{R}^n \times [0, T]$; and that $f$ is square
integrable on $\mathbb{R}^n \times [0, T]$. Let $M_1, M_0 \in \mathbb{R}$ bound, almost everywhere
on $\mathbb{R}^n \times [0, T]$, the spectral norms of the matrix
$\sum_{j=1}^n \partial_{x_j} A^j(x, t)$ of partial derivatives in $x$ and of $B(x, t)$, and set
$\kappa = M_1 + 2 M_0 + 1$. Let $u : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^m$ be $C^1$ on
$\mathbb{R}^n \times [0, T]$, vanish at every time $t \in [0, T]$ outside a fixed compact set of
$\mathbb{R}^n$, and satisfy the system almost everywhere on $\mathbb{R}^n \times [0, T]$. This
wanted statement asserts that for every $t \in [0, T]$,

$$\int_{\mathbb{R}^n} |u(x, t)|^2\,dx \le e^{\kappa t} \Bigl(\int_{\mathbb{R}^n} |u(x, 0)|^2\,dx +
\int_0^t \int_{\mathbb{R}^n} |f(x, s)|^2\,dx\,ds\Bigr).$$

Taking $M_1$ and $M_0$ to be any almost-everywhere bounds, and asking the equation to hold only
almost everywhere, are choices of this statement.

Source: [K. O. Friedrichs, *Symmetric hyperbolic linear differential equations* (Section 3,
pp. 354–358) (not read; unverified)][friedrichs1954symmetric] and [L. C. Evans, *Partial
Differential Equations* (2nd ed., Section 7.3.2, pp. 422–425) (not read;
unverified)][evans2010pde] state the $L^2$ energy estimate and uniqueness for symmetric
hyperbolic systems, for $C^1$ solutions with compact spatial support and for solutions in
$C^1([0, T]; L^2) \cap C([0, T]; H^1)$. -/
public theorem_wanted energy_estimate {n m : ℕ} {T : ℝ}
    {A : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {B : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)} {M₁ M₀ : ℝ}
    (hsym : IsSymmetricHyperbolic T A)
    (hA : ∀ j i k, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ A j p.1 p.2 i k)
      (univ ×ˢ Icc 0 T))
    (hB : ∀ i k, AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ B p.1 p.2 i k)
      (volume.restrict (univ ×ˢ Icc 0 T)))
    (hf : MemLp (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ f p.1 p.2) 2
      (volume.restrict (univ ×ˢ Icc 0 T)))
    (hM₁ : ∀ᵐ p ∂(volume.restrict (univ ×ˢ Icc 0 T)),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i k ↦ ∑ j : Fin n,
        fderiv ℝ (fun y ↦ A j y p.2 i k) p.1 (EuclideanSpace.single j 1))‖ ≤ M₁)
    (hM₀ : ∀ᵐ p ∂(volume.restrict (univ ×ˢ Icc 0 T)),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B p.1 p.2)‖ ≤ M₀)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ u p.1 p.2) (univ ×ˢ Icc 0 T))
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧
      ∀ t ∈ Icc 0 T, ∀ x ∉ K, u x t = 0)
    (heq : ∀ᵐ p ∂(volume.restrict (univ ×ˢ Icc 0 T)),
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ u q.1 q.2) p (0, 1) +
        ∑ j : Fin n, Matrix.toEuclideanCLM (𝕜 := ℝ) (A j p.1 p.2)
          (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ u q.1 q.2) p
            (EuclideanSpace.single j 1, 0)) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (B p.1 p.2) (u p.1 p.2) = f p.1 p.2) :
    ∀ t ∈ Icc 0 T, ∫ x, ‖u x t‖ ^ 2 ≤ Real.exp ((M₁ + 2 * M₀ + 1) * t) *
      ((∫ x, ‖u x 0‖ ^ 2) + ∫ s in (0 : ℝ)..t, ∫ x, ‖f x s‖ ^ 2)

/-- **Uniqueness for symmetric hyperbolic systems.** Let $n, m \in \mathbb{N}$ and
$T \in \mathbb{R}$, with $\mathbb{R}^n$ and $\mathbb{R}^m$ Euclidean, and for $j = 1, \dots, n$ let
$A^j, B : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^{m \times m}$ and
$f : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^m$. Suppose that the system
$\partial_t u + \sum_{j=1}^n A^j(x, t)\,\partial_{x_j} u + B(x, t)\,u = f(x, t)$ is symmetric
hyperbolic, so that $A^j(x, t)$ is symmetric for every $j$, every $x$ and every $t \in [0, T]$;
that every entry of every $A^j$ is $C^1$ on $\mathbb{R}^n \times [0, T]$; and that the entries of
$B$ are almost everywhere strongly measurable on $\mathbb{R}^n \times [0, T]$. Suppose that the
spectral norms of the matrix $\sum_{j=1}^n \partial_{x_j} A^j(x, t)$ of partial derivatives in $x$
and of $B(x, t)$ are bounded by real numbers $M_1$ and $M_0$ almost everywhere on
$\mathbb{R}^n \times [0, T]$. Let $u, v : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^m$ be
$C^1$ on $\mathbb{R}^n \times [0, T]$, vanish at every time $t \in [0, T]$ outside a fixed compact
set of $\mathbb{R}^n$, and satisfy the system almost everywhere on $\mathbb{R}^n \times [0, T]$.
This wanted statement asserts that if $u(x, 0) = v(x, 0)$ for every $x \in \mathbb{R}^n$, then
$u(x, t) = v(x, t)$ for every $x \in \mathbb{R}^n$ and every $t \in [0, T]$. Taking $M_1$ and
$M_0$ to be any almost-everywhere bounds, and asking the equation to hold only almost everywhere,
are choices of this statement.

Source: [K. O. Friedrichs, *Symmetric hyperbolic linear differential equations* (Section 3,
pp. 354–358) (not read; unverified)][friedrichs1954symmetric] and [L. C. Evans, *Partial
Differential Equations* (2nd ed., Section 7.3.2, pp. 422–425) (not read;
unverified)][evans2010pde] state the $L^2$ energy estimate and uniqueness for symmetric
hyperbolic systems, for $C^1$ solutions with compact spatial support and for solutions in
$C^1([0, T]; L^2) \cap C([0, T]; H^1)$. -/
public theorem_wanted eq_of_eq_at_zero {n m : ℕ} {T : ℝ}
    {A : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {B : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)} {M₁ M₀ : ℝ}
    (hsym : IsSymmetricHyperbolic T A)
    (hA : ∀ j i k, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ A j p.1 p.2 i k)
      (univ ×ˢ Icc 0 T))
    (hB : ∀ i k, AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ B p.1 p.2 i k)
      (volume.restrict (univ ×ˢ Icc 0 T)))
    (hM₁ : ∀ᵐ p ∂(volume.restrict (univ ×ˢ Icc 0 T)),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i k ↦ ∑ j : Fin n,
        fderiv ℝ (fun y ↦ A j y p.2 i k) p.1 (EuclideanSpace.single j 1))‖ ≤ M₁)
    (hM₀ : ∀ᵐ p ∂(volume.restrict (univ ×ˢ Icc 0 T)),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B p.1 p.2)‖ ≤ M₀)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ u p.1 p.2) (univ ×ˢ Icc 0 T))
    (hv : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ v p.1 p.2) (univ ×ˢ Icc 0 T))
    (hsuppu : ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧
      ∀ t ∈ Icc 0 T, ∀ x ∉ K, u x t = 0)
    (hsuppv : ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧
      ∀ t ∈ Icc 0 T, ∀ x ∉ K, v x t = 0)
    (hequ : ∀ᵐ p ∂(volume.restrict (univ ×ˢ Icc 0 T)),
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ u q.1 q.2) p (0, 1) +
        ∑ j : Fin n, Matrix.toEuclideanCLM (𝕜 := ℝ) (A j p.1 p.2)
          (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ u q.1 q.2) p
            (EuclideanSpace.single j 1, 0)) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (B p.1 p.2) (u p.1 p.2) = f p.1 p.2)
    (heqv : ∀ᵐ p ∂(volume.restrict (univ ×ˢ Icc 0 T)),
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ v q.1 q.2) p (0, 1) +
        ∑ j : Fin n, Matrix.toEuclideanCLM (𝕜 := ℝ) (A j p.1 p.2)
          (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ v q.1 q.2) p
            (EuclideanSpace.single j 1, 0)) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (B p.1 p.2) (v p.1 p.2) = f p.1 p.2)
    (h0 : ∀ x, u x 0 = v x 0) :
    ∀ x, ∀ t ∈ Icc 0 T, u x t = v x t

/-- **L² energy estimate for finite-energy solutions of symmetric hyperbolic systems.** Let
$n, m \in \mathbb{N}$ and $T \in \mathbb{R}$, with $\mathbb{R}^n$ and $\mathbb{R}^m$ Euclidean, and
for $j = 1, \dots, n$ let $A^j, B : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^{m \times m}$ and
$f : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^m$. Suppose that the system
$\partial_t u + \sum_{j=1}^n A^j(x, t)\,\partial_{x_j} u + B(x, t)\,u = f(x, t)$ is symmetric
hyperbolic, so that $A^j(x, t)$ is symmetric for every $j$, every $x$ and every $t \in [0, T]$;
that every entry of every $A^j$ is $C^1$ on $\mathbb{R}^n \times [0, T]$ and bounded there by a
single constant; that the entries of $B$ are almost everywhere strongly measurable on
$\mathbb{R}^n \times [0, T]$; and that $f$ is square integrable on $\mathbb{R}^n \times [0, T]$.
Let $M_1, M_0 \in \mathbb{R}$ bound, almost everywhere on $\mathbb{R}^n \times [0, T]$, the
spectral norms of the matrix $\sum_{j=1}^n \partial_{x_j} A^j(x, t)$ of partial derivatives in $x$
and of $B(x, t)$, and set $\kappa = M_1 + 2 M_0 + 1$.

Let $u, \dot u : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^m$ and, for $j = 1, \dots, n$,
$D_j u : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^m$. Suppose that every component of $u$,
read as a function of $t$ and then $x$, lies in $C([0, T]; H^1(\mathbb{R}^n))$; that $u$ is $C^1$
on $[0, T]$ as a map into $L^2(\mathbb{R}^n; \mathbb{R}^m)$ with derivative $\dot u$, that is, for
every $t \in [0, T]$ the function $\dot u(\cdot, t)$ is square integrable,
$\|(u(\cdot, s) - u(\cdot, t))/(s - t) - \dot u(\cdot, t)\|_{L^2(\mathbb{R}^n)} \to 0$ as
$s \to t$ within $[0, T] \setminus \{t\}$, and
$\|\dot u(\cdot, s) - \dot u(\cdot, t)\|_{L^2(\mathbb{R}^n)} \to 0$ as $s \to t$ within
$[0, T]$; that for every $t \in [0, T]$, every $j$ and every $i$, the $i$-th component of
$D_j u(t, \cdot)$ is a weak derivative in $x_j$ on $\mathbb{R}^n$ of the $i$-th component of
$u(\cdot, t)$; and that for almost every $t \in [0, T]$,
$\dot u(x, t) + \sum_{j=1}^n A^j(x, t)\,D_j u(t, x) + B(x, t)\,u(x, t) = f(x, t)$ at almost every
$x \in \mathbb{R}^n$. This wanted statement asserts that for every $t \in [0, T]$,

$$\int_{\mathbb{R}^n} |u(x, t)|^2\,dx \le e^{\kappa t} \Bigl(\int_{\mathbb{R}^n} |u(x, 0)|^2\,dx +
\int_0^t \int_{\mathbb{R}^n} |f(x, s)|^2\,dx\,ds\Bigr).$$

Taking $M_1$ and $M_0$ to be any almost-everywhere bounds, and asking the equation to hold only for
almost every $t$, are choices of this statement.

Source: [K. O. Friedrichs, *Symmetric hyperbolic linear differential equations* (Section 3,
pp. 354–358) (not read; unverified)][friedrichs1954symmetric] and [L. C. Evans, *Partial
Differential Equations* (2nd ed., Section 7.3.2, pp. 422–425) (not read;
unverified)][evans2010pde] state the $L^2$ energy estimate and uniqueness for symmetric
hyperbolic systems, for $C^1$ solutions with compact spatial support and for solutions in
$C^1([0, T]; L^2) \cap C([0, T]; H^1)$. -/
public theorem_wanted energy_estimate_finiteEnergy {n m : ℕ} {T : ℝ}
    {A : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {B : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)} {M₁ M₀ : ℝ}
    (hsym : IsSymmetricHyperbolic T A)
    (hA : ∀ j i k, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ A j p.1 p.2 i k)
      (univ ×ˢ Icc 0 T))
    (hAbdd : ∃ C : ℝ, ∀ j x, ∀ t ∈ Icc 0 T, ∀ i k, |A j x t i k| ≤ C)
    (hB : ∀ i k, AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ B p.1 p.2 i k)
      (volume.restrict (univ ×ˢ Icc 0 T)))
    (hf : MemLp (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ f p.1 p.2) 2
      (volume.restrict (univ ×ˢ Icc 0 T)))
    (hM₁ : ∀ᵐ p ∂(volume.restrict (univ ×ˢ Icc 0 T)),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i k ↦ ∑ j : Fin n,
        fderiv ℝ (fun y ↦ A j y p.2 i k) p.1 (EuclideanSpace.single j 1))‖ ≤ M₁)
    (hM₀ : ∀ᵐ p ∂(volume.restrict (univ ×ˢ Icc 0 T)),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B p.1 p.2)‖ ≤ M₀)
    {u u' : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Du : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hH1 : ∀ i, MemCSobolev 1 T univ (fun t x ↦ (u x t).ofLp i))
    (hu' : ∀ t ∈ Icc 0 T, MemLp (fun x ↦ u' x t) 2)
    (hderiv : ∀ t ∈ Icc 0 T, Tendsto
      (fun s ↦ eLpNorm (fun x ↦ (s - t)⁻¹ • (u x s - u x t) - u' x t) 2 volume)
      (𝓝[Icc 0 T \ {t}] t) (𝓝 0))
    (hcont : ∀ t ∈ Icc 0 T,
      Tendsto (fun s ↦ eLpNorm (fun x ↦ u' x s - u' x t) 2 volume) (𝓝[Icc 0 T] t) (𝓝 0))
    (hweak : ∀ t ∈ Icc 0 T, ∀ j i, IsWeakDerivOn univ (Pi.single j 1)
      (fun x ↦ (u x t).ofLp i) (fun x ↦ (Du j t x).ofLp i))
    (heq : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ᵐ x,
      u' x t + ∑ j : Fin n, Matrix.toEuclideanCLM (𝕜 := ℝ) (A j x t) (Du j t x) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (B x t) (u x t) = f x t) :
    ∀ t ∈ Icc 0 T, ∫ x, ‖u x t‖ ^ 2 ≤ Real.exp ((M₁ + 2 * M₀ + 1) * t) *
      ((∫ x, ‖u x 0‖ ^ 2) + ∫ s in (0 : ℝ)..t, ∫ x, ‖f x s‖ ^ 2)

/-- **Uniqueness of finite-energy solutions of symmetric hyperbolic systems.** Let
$n, m \in \mathbb{N}$ and $T \in \mathbb{R}$, with $\mathbb{R}^n$ and $\mathbb{R}^m$ Euclidean, and
for $j = 1, \dots, n$ let $A^j, B : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^{m \times m}$ and
$f : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^m$. Suppose that the system
$\partial_t u + \sum_{j=1}^n A^j(x, t)\,\partial_{x_j} u + B(x, t)\,u = f(x, t)$ is symmetric
hyperbolic, so that $A^j(x, t)$ is symmetric for every $j$, every $x$ and every $t \in [0, T]$;
that every entry of every $A^j$ is $C^1$ on $\mathbb{R}^n \times [0, T]$ and bounded there by a
single constant; and that the entries of $B$ are almost everywhere strongly measurable on
$\mathbb{R}^n \times [0, T]$. Suppose that the spectral norms of the matrix
$\sum_{j=1}^n \partial_{x_j} A^j(x, t)$ of partial derivatives in $x$ and of $B(x, t)$ are bounded
by real numbers $M_1$ and $M_0$ almost everywhere on $\mathbb{R}^n \times [0, T]$.

Call $w : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^m$ a finite-energy solution, with time
derivative $\dot w : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^m$ and weak spatial derivatives
$D_j w : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^m$ for $j = 1, \dots, n$, when every
component of $w$, read as a function of $t$ and then $x$, lies in
$C([0, T]; H^1(\mathbb{R}^n))$; $w$ is $C^1$ on $[0, T]$ as a map into
$L^2(\mathbb{R}^n; \mathbb{R}^m)$ with derivative $\dot w$, that is, for every $t \in [0, T]$ the
function $\dot w(\cdot, t)$ is square integrable,
$\|(w(\cdot, s) - w(\cdot, t))/(s - t) - \dot w(\cdot, t)\|_{L^2(\mathbb{R}^n)} \to 0$ as
$s \to t$ within $[0, T] \setminus \{t\}$, and
$\|\dot w(\cdot, s) - \dot w(\cdot, t)\|_{L^2(\mathbb{R}^n)} \to 0$ as $s \to t$ within
$[0, T]$; for every $t \in [0, T]$, every $j$ and every $i$, the $i$-th component of
$D_j w(t, \cdot)$ is a weak derivative in $x_j$ on $\mathbb{R}^n$ of the $i$-th component of
$w(\cdot, t)$; and for almost every $t \in [0, T]$,
$\dot w(x, t) + \sum_{j=1}^n A^j(x, t)\,D_j w(t, x) + B(x, t)\,w(x, t) = f(x, t)$ at almost every
$x \in \mathbb{R}^n$. This wanted statement asserts that if $u$ and $v$ are finite-energy solutions
with $u(x, 0) = v(x, 0)$ for almost every $x \in \mathbb{R}^n$, then for every $t \in [0, T]$,
$u(x, t) = v(x, t)$ for almost every $x \in \mathbb{R}^n$. Taking $M_1$ and $M_0$ to be any
almost-everywhere bounds, and comparing the initial values almost everywhere, are choices of this
statement.

Source: [K. O. Friedrichs, *Symmetric hyperbolic linear differential equations* (Section 3,
pp. 354–358) (not read; unverified)][friedrichs1954symmetric] and [L. C. Evans, *Partial
Differential Equations* (2nd ed., Section 7.3.2, pp. 422–425) (not read;
unverified)][evans2010pde] state the $L^2$ energy estimate and uniqueness for symmetric
hyperbolic systems, for $C^1$ solutions with compact spatial support and for solutions in
$C^1([0, T]; L^2) \cap C([0, T]; H^1)$. -/
public theorem_wanted ae_eq_of_ae_eq_at_zero_finiteEnergy {n m : ℕ} {T : ℝ}
    {A : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {B : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)} {M₁ M₀ : ℝ}
    (hsym : IsSymmetricHyperbolic T A)
    (hA : ∀ j i k, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ A j p.1 p.2 i k)
      (univ ×ˢ Icc 0 T))
    (hAbdd : ∃ C : ℝ, ∀ j x, ∀ t ∈ Icc 0 T, ∀ i k, |A j x t i k| ≤ C)
    (hB : ∀ i k, AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ B p.1 p.2 i k)
      (volume.restrict (univ ×ˢ Icc 0 T)))
    (hM₁ : ∀ᵐ p ∂(volume.restrict (univ ×ˢ Icc 0 T)),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i k ↦ ∑ j : Fin n,
        fderiv ℝ (fun y ↦ A j y p.2 i k) p.1 (EuclideanSpace.single j 1))‖ ≤ M₁)
    (hM₀ : ∀ᵐ p ∂(volume.restrict (univ ×ˢ Icc 0 T)),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B p.1 p.2)‖ ≤ M₀)
    {u u' v v' : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Du Dv : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hH1u : ∀ i, MemCSobolev 1 T univ (fun t x ↦ (u x t).ofLp i))
    (hu' : ∀ t ∈ Icc 0 T, MemLp (fun x ↦ u' x t) 2)
    (hderivu : ∀ t ∈ Icc 0 T, Tendsto
      (fun s ↦ eLpNorm (fun x ↦ (s - t)⁻¹ • (u x s - u x t) - u' x t) 2 volume)
      (𝓝[Icc 0 T \ {t}] t) (𝓝 0))
    (hcontu : ∀ t ∈ Icc 0 T,
      Tendsto (fun s ↦ eLpNorm (fun x ↦ u' x s - u' x t) 2 volume) (𝓝[Icc 0 T] t) (𝓝 0))
    (hweaku : ∀ t ∈ Icc 0 T, ∀ j i, IsWeakDerivOn univ (Pi.single j 1)
      (fun x ↦ (u x t).ofLp i) (fun x ↦ (Du j t x).ofLp i))
    (hequ : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ᵐ x,
      u' x t + ∑ j : Fin n, Matrix.toEuclideanCLM (𝕜 := ℝ) (A j x t) (Du j t x) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (B x t) (u x t) = f x t)
    (hH1v : ∀ i, MemCSobolev 1 T univ (fun t x ↦ (v x t).ofLp i))
    (hv' : ∀ t ∈ Icc 0 T, MemLp (fun x ↦ v' x t) 2)
    (hderivv : ∀ t ∈ Icc 0 T, Tendsto
      (fun s ↦ eLpNorm (fun x ↦ (s - t)⁻¹ • (v x s - v x t) - v' x t) 2 volume)
      (𝓝[Icc 0 T \ {t}] t) (𝓝 0))
    (hcontv : ∀ t ∈ Icc 0 T,
      Tendsto (fun s ↦ eLpNorm (fun x ↦ v' x s - v' x t) 2 volume) (𝓝[Icc 0 T] t) (𝓝 0))
    (hweakv : ∀ t ∈ Icc 0 T, ∀ j i, IsWeakDerivOn univ (Pi.single j 1)
      (fun x ↦ (v x t).ofLp i) (fun x ↦ (Dv j t x).ofLp i))
    (heqv : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ᵐ x,
      v' x t + ∑ j : Fin n, Matrix.toEuclideanCLM (𝕜 := ℝ) (A j x t) (Dv j t x) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (B x t) (v x t) = f x t)
    (h0 : ∀ᵐ x, u x 0 = v x 0) :
    ∀ t ∈ Icc 0 T, ∀ᵐ x, u x t = v x t

end MathlibExt.Analysis.PDE.SymmetricHyperbolicEnergyWanted
