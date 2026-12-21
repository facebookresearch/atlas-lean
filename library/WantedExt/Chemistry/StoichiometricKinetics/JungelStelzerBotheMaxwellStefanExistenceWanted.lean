/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Jüngel–Stelzer: global existence and entropy dissipation for Maxwell–Stefan systems

For an isothermal, isobaric ideal mixture of $n \ge 3$ species with symmetric positive
Maxwell–Stefan diffusivities $D_{ij} = D_{ji} > 0$, on a bounded domain
$\Omega \subseteq \mathbb R^d$, $d \in \{1, 2, 3\}$, with boundary of class $C^{1,1}$, the
Maxwell–Stefan system

$$\partial_t c_i + \operatorname{div} J_i = 0, \qquad
  \nabla c_i = -\sum_{j \ne i} \frac{c_j J_i - c_i J_j}{D_{ij}}, \qquad
  \sum_i J_i = 0, \qquad \sum_i c_i = 1,$$

with $J_i \cdot \nu = 0$ on $\partial\Omega$ has a global weak solution with $0 \le c_i \le 1$.
The entropy $H(c) = \int_\Omega \sum_i c_i (\ln c_i - 1)\, dx$ is dissipated, and for positive
initial masses the solution converges exponentially in $L^1(\Omega)$ to the homogeneous
composition with the same masses. On the open simplex the flux–force relation is invertible on
the vectors with zero sum.

Source: A. Jüngel and I. V. Stelzer, *Existence analysis of Maxwell–Stefan systems for
multicomponent mixtures*, arXiv:1211.2394v1 (2012), Theorems 1 and 2, Lemma 4 and §§1–4;
published in SIAM Journal on Mathematical Analysis 45 (2013), no. 4, 2421–2440 (published
version not read; unverified).
-/

@[expose] public section

namespace WantedExt.Chemistry.StoichiometricKinetics

open MeasureTheory

/-- **Invertibility of the Maxwell–Stefan flux–force relation.** Let $n \ge 3$, let
$D_{ij} > 0$ with $D_{ij} = D_{ji}$ for all $i \ne j$ (the values $D_{ii}$ are not used), and
let $c \in (0, 1)^n$ with $\sum_i c_i = 1$. Consider the linear map

$$A(c) : \mathbb R^n \to \mathbb R^n, \qquad
  \bigl(A(c) J\bigr)_i = -\sum_{j \ne i} \frac{c_j J_i - c_i J_j}{D_{ij}} .$$

Then $A(c)$ maps every vector with zero sum to a vector with zero sum, and for every
$z \in \mathbb R^n$ with $\sum_i z_i = 0$ there is exactly one $J \in \mathbb R^n$ with
$\sum_i J_i = 0$ and $A(c) J = z$.

Source: A. Jüngel and I. V. Stelzer, *Existence analysis of Maxwell–Stefan systems for
multicomponent mixtures*, arXiv:1211.2394v1 (2012), Lemma 4 and the paragraph after it, with
the matrix $A$ of §2; published in SIAM Journal on Mathematical Analysis 45 (2013), 2421–2440
(published version not read; unverified). The source credits the spectral bound behind it to
D. Bothe, *On the Maxwell–Stefan approach to multicomponent diffusion*, in: Parabolic
Problems, Progress in Nonlinear Differential Equations and Their Applications 80, Birkhäuser,
2011, 81–93, §5 (not read; unverified). -/
public theorem_wanted maxwellStefanMap_bijective_on_zero_sum {n : ℕ}
    (D : Fin n → Fin n → ℝ) (c : Fin n → ℝ) :
    let A : (Fin n → ℝ) → Fin n → ℝ := fun J i ↦
      -∑ j ∈ Finset.univ.erase i, (c j * J i - c i * J j) / D i j
    3 ≤ n → (∀ i j : Fin n, i ≠ j → 0 < D i j ∧ D i j = D j i) →
      (∀ i, 0 < c i ∧ c i < 1) → ∑ i, c i = 1 →
        (∀ J : Fin n → ℝ, ∑ i, J i = 0 → ∑ i, A J i = 0) ∧
        ∀ z : Fin n → ℝ, ∑ i, z i = 0 → ∃! J : Fin n → ℝ, ∑ i, J i = 0 ∧ A J = z

/-- **Jüngel–Stelzer global weak solutions of the Maxwell–Stefan system.** Let $n \ge 3$ and
let $D_{ij} > 0$ with $D_{ij} = D_{ji}$ for all $i \ne j$. Then there is $\kappa > 0$ such
that the following holds for every $d \in \{1, 2, 3\}$, every bounded domain
$\Omega \subseteq \mathbb R^d$ with boundary of class $C^{1,1}$ and all initial data $c^0$.
Here $\Omega$ is open, bounded and connected, and for every boundary point $x_0$ there are
$\rho > 0$, a unit vector $e$ and a continuously differentiable $g : \mathbb R^d \to \mathbb R$
with Lipschitz derivative such that a point $x$ with $\lvert x - x_0 \rvert < \rho$ lies in
$\Omega$ exactly when $(x - x_0) \cdot e < g(P(x - x_0))$, where $P$ is the orthogonal projection
onto the hyperplane orthogonal to $e$. The initial data $c^0 : \mathbb R^d \to \mathbb R^n$ have
components that are almost everywhere strongly measurable on $\Omega$, and almost every
$x \in \Omega$ has $c^0_i(x) \ge 0$ for all $i$ and $\sum_i c^0_i(x) = 1$.

A global weak solution consists of mole fractions $c(t, x) \in \mathbb R^n$, fluxes
$J_i(t, x) \in \mathbb R^d$ and fields $g_i(t, x) \in \mathbb R^d$, almost everywhere strongly
measurable on $(0, \infty) \times \Omega$, such that: almost everywhere on
$(0, \infty) \times \Omega$, $0 \le c_i \le 1$, $\sum_i c_i = 1$, $\sum_i J_i = 0$ and
$2 \sqrt{c_i}\, g_i = -\sum_{j \ne i} (c_j J_i - c_i J_j) / D_{ij}$ for every $i$; the functions
$\lvert g_i \rvert^2$ and $\lvert J_i \rvert$ are integrable on $(0, T) \times \Omega$ for every
$T > 0$; for almost every $t > 0$, $g_i(t, \cdot)$ is the weak gradient of
$\sqrt{c_i(t, \cdot)}$ on $\Omega$, tested against infinitely differentiable compactly
supported vector fields with support in $\Omega$; and for every infinitely differentiable,
compactly supported $\psi : \mathbb R \times \mathbb R^d \to \mathbb R$

$$\int_{(0, \infty) \times \Omega} \bigl(c_i\, \partial_t \psi + J_i \cdot \nabla_x \psi\bigr)
  + \int_\Omega c^0_i\, \psi(0, \cdot) = 0 ,$$

which encodes the balance laws, the no-flux condition and the initial data. Then there is a
global weak solution $(c, J, g)$ such that, with
$H(c) = \int_\Omega \sum_i c_i (\ln c_i - 1)\, dx$ (and $0 \ln 0 = 0$):

1. the masses are conserved: $\int_\Omega c_i(t, x)\, dx = \int_\Omega c^0_i\, dx$ for every
   $t > 0$ and every $i$;
2. $H(c(t)) + \kappa \sum_i \int_{(0, t) \times \Omega} \lvert g_i \rvert^2 \le H(c^0)$ for every
   $t > 0$;
3. if every initial mass $\int_\Omega c^0_i\, dx$ is positive, then there are $C > 0$ and
   $\lambda > 0$ with
   $\sum_i \int_\Omega \lvert c_i(t, x) - \bar c_i \rvert\, dx \le C e^{-\lambda t}$ for every
   $t > 0$, where $\bar c_i = \lvert \Omega \rvert^{-1} \int_\Omega c^0_i\, dx$;
4. every species with zero initial mass vanishes almost everywhere on
   $(0, \infty) \times \Omega$, with zero flux.

The source's Theorem 1 gives a weak solution of the reduced system of $n - 1$ equations (its
system (9) with (3)) with $0 \le c_i \le 1$, and its Theorem 2 gives, for initial data with
positive masses, the decay
$\lVert c_i(t) - \bar c_i \rVert_{L^1(\Omega)} \le C e^{-\lambda t} \sqrt{H^*[c^0]}$ with the
relative entropy $H^*[c^0] = \sum_i \int_\Omega c^0_i \ln(c^0_i / \bar c_i)\, dx$, $C$ depending
only on $\Omega$ and $\lambda$ depending only on $\Omega$ and the $D_{ij}$. The source derives the
entropy–dissipation inequality (14), with a constant depending only on the $D_{ij}$, formally
in §1 and in discrete form in Lemma 9. It does not state clauses 1, 2 and 4, or the formulation
through fluxes and the fields $g_i$, in this form.

Source: A. Jüngel and I. V. Stelzer, *Existence analysis of Maxwell–Stefan systems for
multicomponent mixtures*, arXiv:1211.2394v1 (2012), Theorem 1, Theorem 2, (14), Lemma 9 and
§3; published in SIAM Journal on Mathematical Analysis 45 (2013), 2421–2440 (published version
not read; unverified). -/
public theorem_wanted maxwellStefan_global_weak_solution_entropy_decay {n : ℕ}
    (D : Fin n → Fin n → ℝ) :
    3 ≤ n → (∀ i j : Fin n, i ≠ j → 0 < D i j ∧ D i j = D j i) →
      ∃ κ : ℝ, 0 < κ ∧
        ∀ (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
          (c₀ : EuclideanSpace ℝ (Fin d) → Fin n → ℝ),
          let div : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
              EuclideanSpace ℝ (Fin d) → ℝ := fun φ x ↦
            ∑ k : Fin d, inner ℝ (EuclideanSpace.single k (1 : ℝ))
              (fderiv ℝ φ x (EuclideanSpace.single k 1))
          let domain : Prop := IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
            ∀ x₀ ∈ frontier Ω, ∃ (ρ : ℝ) (e : EuclideanSpace ℝ (Fin d))
              (g : EuclideanSpace ℝ (Fin d) → ℝ) (K : NNReal), 0 < ρ ∧ ‖e‖ = 1 ∧
              ContDiff ℝ 1 g ∧ LipschitzWith K (fderiv ℝ g) ∧
              ∀ x ∈ Metric.ball x₀ ρ,
                (x ∈ Ω ↔ inner ℝ (x - x₀) e < g (x - x₀ - inner ℝ (x - x₀) e • e))
          let initial : Prop :=
            (∀ i, AEStronglyMeasurable (fun x ↦ c₀ x i) (volume.restrict Ω)) ∧
              ∀ᵐ x ∂(volume.restrict Ω), (∀ i, 0 ≤ c₀ x i) ∧ ∑ i, c₀ x i = 1
          let entropy : (EuclideanSpace ℝ (Fin d) → Fin n → ℝ) → ℝ := fun c ↦
            ∫ x in Ω, ∑ i, c x i * (Real.log (c x i) - 1)
          1 ≤ d → d ≤ 3 → domain → initial →
            ∃ (c : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
              (J g : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d)),
              ((∀ i, AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ c p.1 p.2 i)
                  (volume.restrict (Set.Ioi 0 ×ˢ Ω)) ∧
                AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ J p.1 p.2 i)
                  (volume.restrict (Set.Ioi 0 ×ˢ Ω)) ∧
                AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2 i)
                  (volume.restrict (Set.Ioi 0 ×ˢ Ω))) ∧
              (∀ᵐ p ∂(volume.restrict (Set.Ioi 0 ×ˢ Ω)),
                (∀ i, 0 ≤ c p.1 p.2 i ∧ c p.1 p.2 i ≤ 1) ∧ ∑ i, c p.1 p.2 i = 1 ∧
                ∑ i, J p.1 p.2 i = 0 ∧
                ∀ i, (2 * Real.sqrt (c p.1 p.2 i)) • g p.1 p.2 i =
                  -∑ j ∈ Finset.univ.erase i,
                    (D i j)⁻¹ • (c p.1 p.2 j • J p.1 p.2 i - c p.1 p.2 i • J p.1 p.2 j)) ∧
              (∀ T : ℝ, 0 < T → ∀ i,
                IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖g p.1 p.2 i‖ ^ 2)
                  (Set.Ioo 0 T ×ˢ Ω) ∧
                IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖J p.1 p.2 i‖)
                  (Set.Ioo 0 T ×ˢ Ω)) ∧
              (∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ i,
                ∀ φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
                  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
                    tsupport φ ⊆ Ω →
                      ∫ x in Ω, Real.sqrt (c t x i) * div φ x =
                        -∫ x in Ω, inner ℝ (g t x i) (φ x)) ∧
              (∀ i, ∀ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
                ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
                  (∫ p in Set.Ioi 0 ×ˢ Ω, (c p.1 p.2 i * fderiv ℝ ψ p (1, 0) +
                      inner ℝ (J p.1 p.2 i) (gradient (fun z ↦ ψ (p.1, z)) p.2))) +
                    ∫ x in Ω, c₀ x i * ψ (0, x) = 0)) ∧
              (∀ t : ℝ, 0 < t → ∀ i, ∫ x in Ω, c t x i = ∫ x in Ω, c₀ x i) ∧
              (∀ t : ℝ, 0 < t →
                entropy (c t) + κ * ∑ i, ∫ p in Set.Ioo 0 t ×ˢ Ω, ‖g p.1 p.2 i‖ ^ 2 ≤
                  entropy c₀) ∧
              ((∀ i, 0 < ∫ x in Ω, c₀ x i) →
                ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧ ∀ t : ℝ, 0 < t →
                  ∑ i, ∫ x in Ω, |c t x i - (volume Ω).toReal⁻¹ * ∫ y in Ω, c₀ y i| ≤
                    C * Real.exp (-lam * t)) ∧
              ∀ j, ∫ x in Ω, c₀ x j = 0 →
                ∀ᵐ p ∂(volume.restrict (Set.Ioi 0 ×ˢ Ω)), c p.1 p.2 j = 0 ∧ J p.1 p.2 j = 0

end WantedExt.Chemistry.StoichiometricKinetics
