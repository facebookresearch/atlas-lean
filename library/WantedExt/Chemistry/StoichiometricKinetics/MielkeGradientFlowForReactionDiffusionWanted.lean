/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ComplexDetailedBalance
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Mielke's gradient-flow structure for detailed-balanced reaction–diffusion systems

On a bounded domain $\Omega \subseteq \mathbb R^d$ with smooth boundary, the mass-action
reaction–diffusion system

$$\partial_t c_i = \delta_i \Delta c_i - \sum_{r} \kappa_r \bigl(a_r(c) - b_r(c)\bigr)
  (\alpha^r_i - \beta^r_i)$$

with no-flux boundary conditions, where $a_r(c) = c^{\alpha^r} / (c^*)^{\alpha^r}$,
$b_r(c) = c^{\beta^r} / (c^*)^{\beta^r}$ and $c^*$ is a detailed-balance equilibrium with
$\kappa_r = k^r_+ (c^*)^{\alpha^r} = k^r_- (c^*)^{\beta^r}$, is the gradient flow
$\partial_t c = -\mathbb K(c)\, DE(c)$ of the relative entropy
$E(c) = \int_\Omega \sum_i c^*_i \lambda_B(c_i / c^*_i)\, dx$,
$\lambda_B(z) = z \ln z - z + 1$, for the Onsager operator
$\mathbb K(c)\xi = -\operatorname{div}(M(c) \nabla \xi) + H(c)\xi$ with
$M(c) = \operatorname{diag}(\delta_i c_i)$ and
$H(c) = \sum_r \kappa_r \Lambda(a_r, b_r) (\alpha^r - \beta^r) \otimes (\alpha^r - \beta^r)$,
where $\Lambda$ is the logarithmic mean. The operator $\mathbb K(c)$ is symmetric and positive
semidefinite, and the entropy decreases along solutions.

Source: A. Mielke, *A gradient structure for reaction–diffusion systems and for
energy-drift-diffusion systems*, Weierstrass Institute Preprint 1485, Berlin (2010), §3.1,
(3.1), Remarks 3.1 and 3.2, §3.2 and §3.3, which derives the structure on the formal level;
published in Nonlinearity 24 (2011), no. 4, 1329–1346 (published version not read;
unverified).
-/

@[expose] public section

namespace WantedExt.Chemistry.StoichiometricKinetics

open MeasureTheory Domains.Biology.Dynamics.ComplexDetailedBalance
open scoped Topology

/-- **Mielke's Onsager operator is symmetric and positive semidefinite.** Let
$\Omega \subseteq \mathbb R^d$ be a bounded domain with smooth boundary and outer unit normal
$\nu$: $\Omega$ is open, bounded and connected, and near every boundary point $x_0$ there are a
neighborhood $U$ and an infinitely differentiable $\varphi : \mathbb R^d \to \mathbb R$ with
$\Omega \cap U = \{\varphi < 0\} \cap U$, and $\nabla\varphi \ne 0$ and
$\nu = \nabla\varphi / \lvert \nabla\varphi \rvert$ on $U \cap \partial\Omega$. Consider $m$
species and $R$ reactions $\alpha^r \rightleftharpoons \beta^r$ with $\alpha^r \ne \beta^r$ in
$\mathbb N^m$, rate constants $k^r_+, k^r_- > 0$, diffusion coefficients $\delta_i > 0$ and
$c^* \in (0, \infty)^m$ in detailed balance, $k^r_+ (c^*)^{\alpha^r} = k^r_- (c^*)^{\beta^r}$
for every $r$, where $c^{y} = \prod_i c_i^{y_i}$ with $0^0 = 1$. Put
$\kappa_r = k^r_+ (c^*)^{\alpha^r}$, $a_r(c) = c^{\alpha^r} / (c^*)^{\alpha^r}$,
$b_r(c) = c^{\beta^r} / (c^*)^{\beta^r}$, the logarithmic mean
$\Lambda(a, b) = (a - b) / (\ln a - \ln b)$ for $a \ne b$ and $\Lambda(a, a) = a$, and

$$\bigl(\mathbb K(c)\xi\bigr)_i = -\operatorname{div}\bigl(\delta_i c_i \nabla \xi_i\bigr)
  + \sum_r \kappa_r \Lambda\bigl(a_r(c), b_r(c)\bigr) (\alpha^r_i - \beta^r_i)
  \sum_j (\alpha^r_j - \beta^r_j) \xi_j .$$

Let $c : \mathbb R^d \to \mathbb R^m$ be twice continuously differentiable on an open set
containing $\overline\Omega$ and positive on $\overline\Omega$, and let
$\xi, \eta : \mathbb R^d \to \mathbb R^m$ be twice continuously differentiable on an open set
containing $\overline\Omega$ and satisfy the no-flux conditions
$\nu \cdot \delta_i c_i \nabla \xi_i = \nu \cdot \delta_i c_i \nabla \eta_i = 0$ on
$\partial\Omega$ for every $i$. Then

$$\int_\Omega \eta \cdot \mathbb K(c)\xi \, dx = \int_\Omega \xi \cdot \mathbb K(c)\eta \, dx
  \qquad\text{and}\qquad \int_\Omega \xi \cdot \mathbb K(c)\xi \, dx \ge 0 .$$

The source states the symmetric positive semidefinite quadratic form behind this operator on the
formal level; it does not state these integral identities in this form.

Source: A. Mielke, *A gradient structure for reaction–diffusion systems and for
energy-drift-diffusion systems*, Weierstrass Institute Preprint 1485, Berlin (2010), §3.1,
(3.1), Remark 3.1, §3.2 and §3.3; published in Nonlinearity 24 (2011), 1329–1346 (published
version not read; unverified). -/
public theorem_wanted mielke_onsager_symmetric_posSemidef {d m R : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α β : Fin R → Fin m → ℕ) (kp km : Fin R → ℝ) (δ cstar : Fin m → ℝ) :
    let div : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) → ℝ := fun F x ↦
      ∑ k : Fin d, inner ℝ (EuclideanSpace.single k (1 : ℝ))
        (fderiv ℝ F x (EuclideanSpace.single k 1))
    let smooth : Prop := IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
      ∀ x₀ ∈ frontier Ω, ∃ U ∈ 𝓝 x₀, ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∀ x ∈ U, (x ∈ Ω ↔ φ x < 0)) ∧
        ∀ x ∈ U ∩ frontier Ω, gradient φ x ≠ 0 ∧ ν x = ‖gradient φ x‖⁻¹ • gradient φ x
    let balance : Prop :=
      (∀ r, α r ≠ β r) ∧ (∀ r, 0 < kp r ∧ 0 < km r) ∧ (∀ i, 0 < δ i) ∧ (∀ i, 0 < cstar i) ∧
        ∀ r, kp r * monomial cstar (α r) = km r * monomial cstar (β r)
    let kappa : Fin R → ℝ := fun r ↦ kp r * monomial cstar (α r)
    let ratio : (Fin m → ℕ) → (Fin m → ℝ) → ℝ := fun y c ↦ monomial c y / monomial cstar y
    let logMean : ℝ → ℝ → ℝ := fun a b ↦
      if a = b then a else (a - b) / (Real.log a - Real.log b)
    let onsager : (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) →
        (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → Fin m → ℝ :=
      fun c ξ x i ↦ -div (fun y ↦ (δ i * c y i) • gradient (fun z ↦ ξ z i) y) x +
        ∑ r, kappa r * logMean (ratio (α r) (c x)) (ratio (β r) (c x)) *
          ((α r i : ℝ) - (β r i : ℝ)) * ∑ j, ((α r j : ℝ) - (β r j : ℝ)) * ξ x j
    smooth → balance →
      ∀ c ξ η : EuclideanSpace ℝ (Fin d) → Fin m → ℝ,
        (∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 c U) →
        (∀ x ∈ closure Ω, ∀ i, 0 < c x i) →
        (∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 ξ U ∧ ContDiffOn ℝ 2 η U) →
        (∀ x ∈ frontier Ω, ∀ i,
          inner ℝ (ν x) ((δ i * c x i) • gradient (fun z ↦ ξ z i) x) = 0 ∧
            inner ℝ (ν x) ((δ i * c x i) • gradient (fun z ↦ η z i) x) = 0) →
          (∫ x in Ω, ∑ i, η x i * onsager c ξ x i) = (∫ x in Ω, ∑ i, ξ x i * onsager c η x i) ∧
            0 ≤ ∫ x in Ω, ∑ i, ξ x i * onsager c ξ x i

/-- **Mielke's gradient structure.** With $\Omega$, $\nu$, the reactions, $k^r_\pm$,
$\delta_i$, $c^*$, $\kappa_r$, $a_r$, $b_r$, $\Lambda$ and $\mathbb K(c)$ as in the statement on
the Onsager operator (a bounded domain with smooth boundary, detailed balance at
$c^* \in (0, \infty)^m$), let $c : \mathbb R^d \to \mathbb R^m$ be twice continuously
differentiable on an open set containing $\overline\Omega$ and positive on $\overline\Omega$,
and let $DE(c) = \bigl(\ln(c_i / c^*_i)\bigr)_i$. Then at every $x \in \Omega$

$$\delta_i \Delta c_i - \sum_r \kappa_r \bigl(a_r(c) - b_r(c)\bigr)(\alpha^r_i - \beta^r_i)
  = -\bigl(\mathbb K(c)\, DE(c)\bigr)_i \qquad\text{for every } i,$$

where $\Delta c_i = \operatorname{div} \nabla c_i$, and at every $x \in \partial\Omega$ the flux
$\nu \cdot \delta_i c_i \nabla (DE(c))_i$ equals $\delta_i\, \nu \cdot \nabla c_i$ for every
$i$. So the no-flux condition of $\mathbb K(c)$ applied to $DE(c)$ is the Neumann condition
$\nu \cdot \nabla c_i = 0$, and the reaction–diffusion system with no-flux boundary conditions
is $\partial_t c = -\mathbb K(c)\, DE(c)$. The source states this gradient form on the formal
level; the pointwise boundary identity is not stated in the source.

Source: A. Mielke, *A gradient structure for reaction–diffusion systems and for
energy-drift-diffusion systems*, Weierstrass Institute Preprint 1485, Berlin (2010), §3.1,
(3.1), Remark 3.1, §3.2 and §3.3; published in Nonlinearity 24 (2011), 1329–1346 (published
version not read; unverified). -/
public theorem_wanted mielke_rd_eq_neg_onsager_entropy_derivative {d m R : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α β : Fin R → Fin m → ℕ) (kp km : Fin R → ℝ) (δ cstar : Fin m → ℝ) :
    let div : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) → ℝ := fun F x ↦
      ∑ k : Fin d, inner ℝ (EuclideanSpace.single k (1 : ℝ))
        (fderiv ℝ F x (EuclideanSpace.single k 1))
    let smooth : Prop := IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
      ∀ x₀ ∈ frontier Ω, ∃ U ∈ 𝓝 x₀, ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∀ x ∈ U, (x ∈ Ω ↔ φ x < 0)) ∧
        ∀ x ∈ U ∩ frontier Ω, gradient φ x ≠ 0 ∧ ν x = ‖gradient φ x‖⁻¹ • gradient φ x
    let balance : Prop :=
      (∀ r, α r ≠ β r) ∧ (∀ r, 0 < kp r ∧ 0 < km r) ∧ (∀ i, 0 < δ i) ∧ (∀ i, 0 < cstar i) ∧
        ∀ r, kp r * monomial cstar (α r) = km r * monomial cstar (β r)
    let kappa : Fin R → ℝ := fun r ↦ kp r * monomial cstar (α r)
    let ratio : (Fin m → ℕ) → (Fin m → ℝ) → ℝ := fun y c ↦ monomial c y / monomial cstar y
    let logMean : ℝ → ℝ → ℝ := fun a b ↦
      if a = b then a else (a - b) / (Real.log a - Real.log b)
    let onsager : (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) →
        (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → Fin m → ℝ :=
      fun c ξ x i ↦ -div (fun y ↦ (δ i * c y i) • gradient (fun z ↦ ξ z i) y) x +
        ∑ r, kappa r * logMean (ratio (α r) (c x)) (ratio (β r) (c x)) *
          ((α r i : ℝ) - (β r i : ℝ)) * ∑ j, ((α r j : ℝ) - (β r j : ℝ)) * ξ x j
    let DE : (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → Fin m → ℝ :=
      fun c x i ↦ Real.log (c x i / cstar i)
    smooth → balance →
      ∀ c : EuclideanSpace ℝ (Fin d) → Fin m → ℝ,
        (∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 c U) →
        (∀ x ∈ closure Ω, ∀ i, 0 < c x i) →
          (∀ x ∈ Ω, ∀ i, δ i * div (gradient fun z ↦ c z i) x -
              ∑ r, kappa r * (ratio (α r) (c x) - ratio (β r) (c x)) *
                ((α r i : ℝ) - (β r i : ℝ)) = -onsager c (DE c) x i) ∧
          ∀ x ∈ frontier Ω, ∀ i,
            inner ℝ (ν x) ((δ i * c x i) • gradient (fun z ↦ DE c z i) x) =
              δ i * inner ℝ (ν x) (gradient (fun z ↦ c z i) x)

/-- **Mielke's entropy dissipation.** With $\Omega$, $\nu$, the reactions, $k^r_\pm$,
$\delta_i$, $c^*$, $\kappa_r$, $a_r$ and $b_r$ as in the statement on the Onsager operator (a
bounded domain with smooth boundary, detailed balance at $c^* \in (0, \infty)^m$), let

$$E(c) = \int_\Omega \sum_i c^*_i\, \lambda_B\bigl(c_i / c^*_i\bigr)\, dx, \qquad
  \lambda_B(z) = z \ln z - z + 1,$$

$$\mathcal D(c) = \int_\Omega \sum_i \delta_i c_i \lvert \nabla \ln c_i \rvert^2 \, dx
  + \int_\Omega \sum_r \kappa_r \bigl(a_r(c) - b_r(c)\bigr) \ln\frac{a_r(c)}{b_r(c)} \, dx .$$

Let $t_0, t_1$ be real numbers and let $c : \mathbb R \times \mathbb R^d \to \mathbb R^m$ be
twice continuously differentiable on $(t_0, t_1) \times U$ for an open set $U$ containing
$\overline\Omega$, positive on $(t_0, t_1) \times \overline\Omega$, with
$\partial_t c_i = \delta_i \Delta c_i - \sum_r \kappa_r (a_r(c) - b_r(c))(\alpha^r_i -
\beta^r_i)$ in $(t_0, t_1) \times \Omega$ and $\nu \cdot \nabla c_i = 0$ on
$(t_0, t_1) \times \partial\Omega$. Then for every $t \in (t_0, t_1)$ the function
$\tau \mapsto E(c(\tau))$ is differentiable at $t$ with derivative $-\mathcal D(c(t))$, and
$\mathcal D(c(t)) \ge 0$. The source does not state this dissipation identity; it follows from
the gradient structure the source derives on the formal level.

Source: A. Mielke, *A gradient structure for reaction–diffusion systems and for
energy-drift-diffusion systems*, Weierstrass Institute Preprint 1485, Berlin (2010), §3.1,
Remarks 3.1 and 3.2, and §3.3; published in Nonlinearity 24 (2011), 1329–1346 (published
version not read; unverified). -/
public theorem_wanted mielke_entropy_dissipation {d m R : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α β : Fin R → Fin m → ℕ) (kp km : Fin R → ℝ) (δ cstar : Fin m → ℝ) :
    let div : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) → ℝ := fun F x ↦
      ∑ k : Fin d, inner ℝ (EuclideanSpace.single k (1 : ℝ))
        (fderiv ℝ F x (EuclideanSpace.single k 1))
    let smooth : Prop := IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
      ∀ x₀ ∈ frontier Ω, ∃ U ∈ 𝓝 x₀, ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∀ x ∈ U, (x ∈ Ω ↔ φ x < 0)) ∧
        ∀ x ∈ U ∩ frontier Ω, gradient φ x ≠ 0 ∧ ν x = ‖gradient φ x‖⁻¹ • gradient φ x
    let balance : Prop :=
      (∀ r, α r ≠ β r) ∧ (∀ r, 0 < kp r ∧ 0 < km r) ∧ (∀ i, 0 < δ i) ∧ (∀ i, 0 < cstar i) ∧
        ∀ r, kp r * monomial cstar (α r) = km r * monomial cstar (β r)
    let kappa : Fin R → ℝ := fun r ↦ kp r * monomial cstar (α r)
    let ratio : (Fin m → ℕ) → (Fin m → ℝ) → ℝ := fun y c ↦ monomial c y / monomial cstar y
    let rd : (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → Fin m → ℝ :=
      fun c x i ↦ δ i * div (gradient fun z ↦ c z i) x -
        ∑ r, kappa r * (ratio (α r) (c x) - ratio (β r) (c x)) * ((α r i : ℝ) - (β r i : ℝ))
    let entropy : (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → ℝ := fun c ↦
      ∫ x in Ω, ∑ i, cstar i *
        (c x i / cstar i * Real.log (c x i / cstar i) - c x i / cstar i + 1)
    let dissipation : (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → ℝ := fun c ↦
      (∫ x in Ω, ∑ i, δ i * c x i * ‖gradient (fun z ↦ Real.log (c z i)) x‖ ^ 2) +
        ∫ x in Ω, ∑ r, kappa r * (ratio (α r) (c x) - ratio (β r) (c x)) *
          Real.log (ratio (α r) (c x) / ratio (β r) (c x))
    smooth → balance →
      ∀ (c : ℝ → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (t₀ t₁ : ℝ),
        (∃ U, IsOpen U ∧ closure Ω ⊆ U ∧
          ContDiffOn ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ c p.1 p.2)
            (Set.Ioo t₀ t₁ ×ˢ U)) →
        (∀ t ∈ Set.Ioo t₀ t₁, ∀ x ∈ closure Ω, ∀ i, 0 < c t x i) →
        (∀ t ∈ Set.Ioo t₀ t₁, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ c τ x) (rd (c t) x) t) →
        (∀ t ∈ Set.Ioo t₀ t₁, ∀ x ∈ frontier Ω, ∀ i,
          inner ℝ (ν x) (gradient (fun z ↦ c t z i) x) = 0) →
          ∀ t ∈ Set.Ioo t₀ t₁,
            HasDerivAt (fun τ ↦ entropy (c τ)) (-dissipation (c t)) t ∧ 0 ≤ dissipation (c t)

/-- **Mielke's equality case for the dissipation.** With $\Omega$, $\nu$, the reactions,
$k^r_\pm$, $\delta_i$, $c^*$, $\kappa_r$, $a_r$ and $b_r$ as in the statement on the Onsager
operator (a bounded domain with smooth boundary, detailed balance at $c^* \in (0, \infty)^m$),
and the dissipation $\mathcal D$ as in the entropy-dissipation statement, let
$c : \mathbb R^d \to \mathbb R^m$ be twice continuously differentiable on an open set
containing $\overline\Omega$ and positive on $\overline\Omega$. Then $\mathcal D(c) = 0$ if and
only if $c$ is constant on $\Omega$ and every reaction is in equilibrium on $\Omega$:
$a_r(c(x)) = b_r(c(x))$ for every $x \in \Omega$ and every $r$. The source characterizes the
kernel of the underlying quadratic form (§3.3); it does not state this equality case in this
form.

Source: A. Mielke, *A gradient structure for reaction–diffusion systems and for
energy-drift-diffusion systems*, Weierstrass Institute Preprint 1485, Berlin (2010), §3.3;
published in Nonlinearity 24 (2011), 1329–1346 (published version not read; unverified). -/
public theorem_wanted mielke_dissipation_eq_zero_iff {d m R : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α β : Fin R → Fin m → ℕ) (kp km : Fin R → ℝ) (δ cstar : Fin m → ℝ) :
    let smooth : Prop := IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
      ∀ x₀ ∈ frontier Ω, ∃ U ∈ 𝓝 x₀, ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∀ x ∈ U, (x ∈ Ω ↔ φ x < 0)) ∧
        ∀ x ∈ U ∩ frontier Ω, gradient φ x ≠ 0 ∧ ν x = ‖gradient φ x‖⁻¹ • gradient φ x
    let balance : Prop :=
      (∀ r, α r ≠ β r) ∧ (∀ r, 0 < kp r ∧ 0 < km r) ∧ (∀ i, 0 < δ i) ∧ (∀ i, 0 < cstar i) ∧
        ∀ r, kp r * monomial cstar (α r) = km r * monomial cstar (β r)
    let kappa : Fin R → ℝ := fun r ↦ kp r * monomial cstar (α r)
    let ratio : (Fin m → ℕ) → (Fin m → ℝ) → ℝ := fun y c ↦ monomial c y / monomial cstar y
    let dissipation : (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → ℝ := fun c ↦
      (∫ x in Ω, ∑ i, δ i * c x i * ‖gradient (fun z ↦ Real.log (c z i)) x‖ ^ 2) +
        ∫ x in Ω, ∑ r, kappa r * (ratio (α r) (c x) - ratio (β r) (c x)) *
          Real.log (ratio (α r) (c x) / ratio (β r) (c x))
    smooth → balance →
      ∀ c : EuclideanSpace ℝ (Fin d) → Fin m → ℝ,
        (∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 c U) →
        (∀ x ∈ closure Ω, ∀ i, 0 < c x i) →
          (dissipation c = 0 ↔
            (∀ x ∈ Ω, ∀ y ∈ Ω, c x = c y) ∧
              ∀ x ∈ Ω, ∀ r, ratio (α r) (c x) = ratio (β r) (c x))

end WantedExt.Chemistry.StoichiometricKinetics
