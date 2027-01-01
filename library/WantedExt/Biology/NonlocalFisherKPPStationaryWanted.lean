/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Only constant bounded stationary states for the nonlocal Fisher–KPP equation

The nonlocal Fisher–KPP equation `u_t = Δu + μu(1 - φ ∗ u)` on `ℝᵈ` models a population
whose per-capita growth is limited by competition with neighbors weighted by a kernel `φ`.
For an admissible kernel and `σ > 0`, after the rescaling `x̃ = σx` with `μ = σ²`, its
stationary equation becomes
`0 = Δu + u(1 - φ_σ ∗ u)` with `φ_σ(x) = σ⁻ᵈ φ(x / σ)`, concentrating to a Dirac mass
as `σ → 0⁺`. For small nonlocality, the only nonnegative bounded classical solutions with
an a priori `C²_b` bound are the constants `u ≡ 0` and `u ≡ 1`.
-/

@[expose] public section

namespace WantedExt.Biology.NonlocalFisherKPPStationaryWanted

open MeasureTheory Laplacian
open scoped Convolution

/-- **Admissible competition kernel.** For an integer $d \ge 0$, a function
$\varphi \colon \mathbb{R}^d \to \mathbb{R}$ is an admissible kernel (assumption (A) of
Achleitner and Kuehn) when it is Lebesgue integrable on $\mathbb{R}^d$, nonnegative everywhere,
and $\int_{\mathbb{R}^d} \varphi(x)\,dx = 1$. The case $d = 0$, where $\mathbb{R}^0$ is a single
point, is included. -/
structure IsAdmissibleKernel (d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  integrable : Integrable φ volume
  nonneg : ∀ x, 0 ≤ φ x
  integral_eq_one : ∫ x, φ x ∂volume = 1

/-- **Rescaled kernel.** For an integer $d \ge 0$, a function
$\varphi \colon \mathbb{R}^d \to \mathbb{R}$ and a real $\sigma$, the function
$\varphi_\sigma \colon \mathbb{R}^d \to \mathbb{R}$ given by
$\varphi_\sigma(x) = \sigma^{-d}\,\varphi(x/\sigma)$ for $\sigma \ne 0$, where $\sigma^{-d}$ is the
signed power when $\sigma < 0$. At $\sigma = 0$, with the convention $0^{-1} = 0$, it is the zero
function when $d \ge 1$ and takes the value $\varphi(0)$ when $d = 0$. -/
noncomputable def scaledKernel (d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x => (σ ^ d)⁻¹ * φ (σ⁻¹ • x)

open Classical in
/-- **Nonlocal competition term.** For an integer $d \ge 0$, functions
$\varphi, u \colon \mathbb{R}^d \to \mathbb{R}$, a real $\sigma$ and $x \in \mathbb{R}^d$: if
$\sigma \ne 0$, the convolution
$(\varphi_\sigma * u)(x) = \int_{\mathbb{R}^d} \varphi_\sigma(y)\,u(x - y)\,dy$ with the
rescaled kernel $\varphi_\sigma(y) = \sigma^{-d}\varphi(y/\sigma)$, taken to be $0$ when the
integrand is not integrable; if $\sigma = 0$, the value $u(x)$. -/
noncomputable def nonlocalTerm (d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x => if σ = 0 then u x else (scaledKernel d φ σ ⋆ u) x

/-- **Uniform C² bound.** For an integer $d \ge 0$, a function
$u \colon \mathbb{R}^d \to \mathbb{R}$ and a real $K$: $u$ is twice continuously differentiable
and, for every $x \in \mathbb{R}^d$, $|u(x)| \le K$, $\|Du(x)\| \le K$ and
$\|D^2u(x)\| \le K$, where $Du(x)$ is the derivative of $u$ at $x$ as a linear map and
$D^2u(x)$ its second derivative as a bilinear map, each with its operator norm. This is the a
priori bound $\|u\|_{C^2_b} \le K$ of the source, up to the norm convention on the three
components. When $K < 0$, no function satisfies it. -/
structure IsC2Bounded (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 u
  bound : ∀ x, |u x| ≤ K
  bound_deriv : ∀ x, ‖fderiv ℝ u x‖ ≤ K
  bound_deriv2 : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ K

/-- **Stationary solution of the rescaled nonlocal Fisher–KPP equation.** For an integer
$d \ge 0$, a function $\varphi \colon \mathbb{R}^d \to \mathbb{R}$, a real $\sigma$ and a function
$u \colon \mathbb{R}^d \to \mathbb{R}$: for every $x \in \mathbb{R}^d$,
$\Delta u(x) + u(x)\,(1 - N(x)) = 0$, where $N(x) = (\varphi_\sigma * u)(x)$ is the convolution
with the rescaled kernel $\varphi_\sigma(y) = \sigma^{-d}\varphi(y/\sigma)$, taken to be $0$ when
the integrand is not integrable, for $\sigma \ne 0$, and $N(x) = u(x)$ for $\sigma = 0$. Here
$\Delta u(x)$ is the trace of the iterated Fréchet derivative, with missing derivatives
set to zero. For $C^2$ functions this equals $\sum_{i=1}^d \partial_i^2 u(x)$. Every real
$\sigma$ is allowed, negative
ones included, and so is $d = 0$. -/
def IsStationarySolution (d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x, (Δ u) x + u x * (1 - nonlocalTerm d φ σ u x) = 0

/-- **Stationary solution of the nonlocal Fisher–KPP equation.** For an integer $d \ge 0$, a
function $\varphi \colon \mathbb{R}^d \to \mathbb{R}$, a real $\mu$ and a function
$u \colon \mathbb{R}^d \to \mathbb{R}$: for every $x \in \mathbb{R}^d$,
$\Delta u(x) + \mu\,u(x)\,(1 - (\varphi * u)(x)) = 0$, where
$(\varphi * u)(x) = \int_{\mathbb{R}^d} \varphi(y)\,u(x - y)\,dy$, taken to be $0$ when the
integrand is not integrable, and $\Delta u$ is the Laplacian, built from the derivatives of $u$,
which are taken to be $0$ where they do not exist. Every real $\mu$ is allowed: $\mu = 0$ gives
$\Delta u = 0$, and negative $\mu$ is included, as is $d = 0$. -/
def IsStationarySolutionMu (d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x, (Δ u) x + μ * u x * (1 - (φ ⋆ u) x) = 0

/-- **Only constant bounded stationary states for small nonlocality** (Achleitner–Kuehn,
Theorem 2.1). Assume (A): `φ ∈ L¹(ℝᵈ)`, `φ ≥ 0`, `∫ φ = 1`. For every `K > 1` there
is `σ₀ > 0` (and `μ₀ > 0`) such that, for `σ ∈ [0, σ₀]` (respectively
`μ ∈ (0, μ₀]`), the only nonnegative bounded classical solutions `u ∈ C²_b(ℝᵈ)` with
`‖u‖_{C²_b} ≤ K` of the stationary nonlocal Fisher–KPP equation are `u ≡ 0` and `u ≡ 1`.

The first conjunct is the rescaled form `0 = Δu + u (1 - φ_σ ∗ u)` with
`φ_σ(x) = σ⁻ᵈ φ(x / σ)`; at `σ = 0` the competition term is the local value `u x`. The
second conjunct is the unscaled form `0 = Δu + μu(1 - φ ∗ u)`. The `C²_b` bound is `IsC2Bounded`:
`u` is `C²` and `u`, `Du`, `D²u` are each bounded by `K`.

Source: Franz Achleitner and Christian Kuehn, "On Bounded Positive Stationary Solutions
for a Nonlocal Fisher-KPP Equation", arXiv:1307.3480v4 (2014), assumption (A), equations (3),
(5) and (6), Theorem 2.1 (Theorem 1.1 there is the `d = 1` result of Berestycki et al.);
published in Nonlinear Anal. 112 (2015) 15–29, https://doi.org/10.1016/j.na.2014.09.004. -/
public theorem_wanted stationary_onlyConstants {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : IsAdmissibleKernel d φ) :
    (∀ K : ℝ, 1 < K → ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 ≤ σ → σ ≤ σ₀ →
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, (∀ x, 0 ≤ u x) → IsC2Bounded d u K →
        (IsStationarySolution d φ σ u ↔ (∀ x, u x = 0) ∨ (∀ x, u x = 1))) ∧
    (∀ K : ℝ, 1 < K → ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, (∀ x, 0 ≤ u x) → IsC2Bounded d u K →
        (IsStationarySolutionMu d φ μ u ↔ (∀ x, u x = 0) ∨ (∀ x, u x = 1)))

end WantedExt.Biology.NonlocalFisherKPPStationaryWanted
