/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.MolecularDynamics.ClampedNuclei
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Klein–Martinez–Seiler–Wang Born–Oppenheimer expansion theorem

Near a nondegenerate minimum $x_0$ of an isolated electronic level $\lambda(x)$, the low-lying
eigenvalues of $H(h) = -h^2\Delta_x \otimes 1 + H_e(x)$ are $\lambda(x_0) + he$ plus
corrections with a complete asymptotic expansion in powers of $h^{1/2}$, where $e$ is an
eigenvalue of the harmonic oscillator $K = -\Delta_y + \frac12\langle y, Ay \rangle$ and $A$
is the Hessian of $\lambda$ at $x_0$.

## Conventions

* The parameter $h > 0$ stands for the square root of a ratio of electronic to nuclear mass;
  nothing below depends on this interpretation.
* $L^2(\mathbb R^n; \mathcal H_e)$ is the space of square-integrable functions with values in
  the electronic Hilbert space $\mathcal H_e$, and $H(h)$ is the self-adjoint realization of
  $-h^2\Delta + H_e(x)$ from smooth compactly supported functions $f$ with $f(x)$ in the
  domain of $H_e(x)$ and $x \mapsto H_e(x) f(x)$ continuous.
* Hypothesis (H1), smoothness of the electronic family, is stated as follows: near every point
  a strongly continuous family of unitary operators $U(x)$ (coordinate changes in the electronic
  variables) conjugates $H_e(x)$ to operators $K(x)$ from a common normed space $\mathcal D$,
  injected continuously into $\mathcal H_e$, that depend smoothly on $x$ as bounded operators
  from $\mathcal D$ to $\mathcal H_e$; and for $v \in \mathcal D$ the map
  $x \mapsto U(x)^{-1} v$ is differentiable with derivatives given by smooth families of bounded
  operators from $\mathcal D$ to $\mathcal H_e$.
* $\lambda$ is twice continuously differentiable at $x_0$, so that its Hessian is a genuine
  second derivative.
* That the window holds exactly one eigenvalue, counted with multiplicity, is stated as: the
  spectrum of $H(h)$ in the window is a single point, with one-dimensional eigenspace.
* The Laplacian is the sum of the second derivatives along the coordinate directions.

## References

* M. Klein, A. Martinez, R. Seiler and X. P. Wang, *On the Born-Oppenheimer expansion for polyatomic
  molecules*, Communications in Mathematical Physics 143 (1992), 607–639, abstract, read through the
  publisher's landing page; https://doi.org/10.1007/bf02099269.
* T. Jecko, *On the mathematical treatment of the Born-Oppenheimer approximation*, Journal of
  Mathematical Physics 55 (2014), 053504, §3, Eqs. (3.6)–(3.9) and the remark after them, p. 7; §4,
  pp. 9 and 12; §6, pp. 18–19; numbers from arXiv:1303.5833v7; https://doi.org/10.1063/1.4870855.
* B. Simon, *Semiclassical analysis of low lying eigenvalues. I. Non-degenerate minima: asymptotic
  expansions*, Annales de l'Institut Henri Poincaré Section A 38 (1983), 295–308, §1, Eqs. (3) and
  (6), pp. 296 and 298; http://www.numdam.org/item/AIHPA_1983__38_3_295_0/.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.MolecularDynamics

open Domains.Chemistry.MolecularDynamics

open MeasureTheory Filter Topology
open scoped InnerProductSpace

open Classical in
/-- For a family $H_e(x)$, $x \in \mathbb R^n$, of operators on a complex Hilbert space
$\mathcal H_e$ and $h \in \mathbb R$, the operator $H$ on $L^2(\mathbb R^n; \mathcal H_e)$ is the
self-adjoint realization of $-h^2\Delta_x \otimes 1 + H_e(x)$ from the smooth compactly
supported functions $f$ with $f(x)$ in the domain of $H_e(x)$ for every $x$ and
$x \mapsto H_e(x) f(x)$ continuous.

Source: T. Jecko, *On the mathematical treatment of the Born-Oppenheimer approximation*, Journal
of Mathematical Physics 55 (2014), 053504, §3, Eqs. (3.7) and (3.9), p. 7, the nuclear kinetic
energy plus the direct integral of the electronic Hamiltonians $Q(x)$, with the remark after
Eq. (3.9) that Klein, Martinez, Seiler and Wang move the reduced masses into the interaction, and
§4, p. 9, where the inverse reduced masses carry the factor $\epsilon^2$ in their work; numbers
from arXiv:1303.5833v7; https://doi.org/10.1063/1.4870855. The cited survey does not fix a
domain; the realization from smooth compactly supported functions is part of this definition. -/
def IsFibredSchrodinger {n : ℕ} {𝓗e : Type} [NormedAddCommGroup 𝓗e] [InnerProductSpace ℂ 𝓗e]
    [CompleteSpace 𝓗e] (He : (Fin n → ℝ) → 𝓗e →ₗ.[ℂ] 𝓗e) (h : ℝ)
    (H : Lp 𝓗e 2 (volume : Measure (Fin n → ℝ)) →ₗ.[ℂ] Lp 𝓗e 2 (volume : Measure (Fin n → ℝ))) :
    Prop :=
  IsSelfAdjointRealization volume
    {f | (∀ k : ℕ, ContDiff ℝ k f) ∧ HasCompactSupport f ∧ (∀ x, f x ∈ (He x).domain) ∧
      Continuous (fun x => if hx : f x ∈ (He x).domain then He x ⟨f x, hx⟩ else 0)}
    (fun f x => (-(h ^ 2)) • directionalLaplacian (fun c : Fin n => Pi.single c (1 : ℝ)) f x +
      if hx : f x ∈ (He x).domain then He x ⟨f x, hx⟩ else 0) H

/-- For a real $n \times n$ matrix $A$, the operator $K$ is the harmonic oscillator
$-\Delta_y + \frac12 \sum_{i,j} y_i A_{ij} y_j$ on $L^2(\mathbb R^n)$: its self-adjoint
realization from the smooth compactly supported functions.

Source: B. Simon, *Semiclassical analysis of low lying eigenvalues. I. Non-degenerate minima:
asymptotic expansions*, Annales de l'Institut Henri Poincaré Section A 38 (1983), 295–308, §1,
Eq. (6), p. 298, the operator $K^a = -\Delta + g(x^{(a)}) + \sum_{i,j} A^a_{ij} x_i x_j$, taken
with $g = 0$, where by Eq. (3), p. 296, $A^a$ is half the Hessian of the potential at its
minimum; here $A$ is the Hessian, hence the factor $\frac12$;
http://www.numdam.org/item/AIHPA_1983__38_3_295_0/. The cited paper does not fix a domain; the
realization from smooth compactly supported functions is part of this definition. -/
def IsHarmonicOscillator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (K : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :
    Prop :=
  IsSelfAdjointRealization volume {f | (∀ k : ℕ, ContDiff ℝ k f) ∧ HasCompactSupport f}
    (fun f y => -directionalLaplacian (fun c : Fin n => Pi.single c (1 : ℝ)) f y +
      (((1 / 2 : ℝ) * ∑ i, ∑ j, y i * A i j * y j : ℝ) : ℂ) * f y) K

/-- Hypothesis (H1) for a family $H_e(x)$, $x \in \mathbb R^n$, of operators on a complex
Hilbert space $\mathcal H_e$: every $x_0$ has an open neighbourhood $O$, a normed space
$\mathcal D$ with an injective bounded linear map $\iota : \mathcal D \to \mathcal H_e$,
unitary operators $U(x)$ of $\mathcal H_e$ and bounded operators
$K(x) : \mathcal D \to \mathcal H_e$ such that, on $O$, $x \mapsto U(x)\varphi$ is continuous
for every $\varphi$, $K$ is smooth, there are smooth families $A_j(x)$ of bounded operators
from $\mathcal D$ to $\mathcal H_e$ with $x \mapsto U(x)^{-1}\iota v$ differentiable and
$U(x)\,\partial_j\big(U(\cdot)^{-1}\iota v\big)(x) = A_j(x) v$ for every $v \in \mathcal D$,
the domain of $H_e(x)$ consists of the $\varphi$ with $U(x)\varphi$ in the image of $\iota$, and
$U(x) H_e(x)\varphi = K(x) d$ whenever $\iota d = U(x)\varphi$.

Source: T. Jecko, *On the mathematical treatment of the Born-Oppenheimer approximation*, Journal
of Mathematical Physics 55 (2014), 053504, §4, p. 12, the paragraph on the trick of Hunziker that
Klein, Martinez, Seiler and Wang use: a change of the electronic variables depending on the
nuclear position, made only locally near each position $x_0$, after which the singularities of
the electronic Hamiltonian no longer depend on the nuclear position; numbers from
arXiv:1303.5833v7; https://doi.org/10.1063/1.4870855. The cited survey does not state the
hypothesis in the operator form above; that form is part of this definition. -/
def IsLocallySmoothFamily {n : ℕ} {𝓗e : Type} [NormedAddCommGroup 𝓗e]
    [InnerProductSpace ℂ 𝓗e] (He : (Fin n → ℝ) → 𝓗e →ₗ.[ℂ] 𝓗e) : Prop :=
  ∀ x₀ : Fin n → ℝ, ∃ O : Set (Fin n → ℝ), IsOpen O ∧ x₀ ∈ O ∧
    ∃ (𝒟 : Type) (_ : NormedAddCommGroup 𝒟) (_ : NormedSpace ℂ 𝒟) (ι : 𝒟 →L[ℂ] 𝓗e),
      Function.Injective ι ∧
      ∃ (U : (Fin n → ℝ) → 𝓗e ≃ₗᵢ[ℂ] 𝓗e) (K : (Fin n → ℝ) → 𝒟 →L[ℂ] 𝓗e),
        (∀ φ : 𝓗e, ContinuousOn (fun x => U x φ) O) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) K O ∧
        (∃ Agen : Fin n → (Fin n → ℝ) → 𝒟 →L[ℂ] 𝓗e,
          (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (Agen j) O) ∧
          ∀ (v : 𝒟), ∀ x ∈ O, DifferentiableAt ℝ (fun y => (U y).symm (ι v)) x ∧
            ∀ j, U x (fderiv ℝ (fun y => (U y).symm (ι v)) x (Pi.single j 1)) = Agen j x v) ∧
        ∀ x ∈ O, (∀ φ : 𝓗e, φ ∈ (He x).domain ↔ U x φ ∈ Set.range ι) ∧
          ∀ (φ : (He x).domain) (d : 𝒟), ι d = U x φ → U x (He x φ) = K x d

/-- **Klein–Martinez–Seiler–Wang theorem.** Let $H_e(x)$, $x \in \mathbb R^n$, be self-adjoint
operators on a complex Hilbert space $\mathcal H_e$, bounded below uniformly in $x$, satisfying
(H1); (H2) on an open set $\Omega \ni x_0$ the bottom $\lambda(x)$ of the spectrum of $H_e(x)$ is
a simple eigenvalue with the rest of the spectrum in $[\lambda(x) + g, \infty)$ for some
$g > 0$; and (H3) $\lambda$ has its unique minimum on $\Omega$ at $x_0$, is twice continuously
differentiable there with positive definite Hessian $A$, $\inf_{\Omega \setminus N} \lambda >
\lambda(x_0)$ for every neighbourhood $N$ of $x_0$, and the spectra of the $H_e(x)$ with
$x \notin \Omega$ lie above $\lambda(x_0) + \varepsilon$ for some $\varepsilon > 0$. Let $e$ be a
simple isolated eigenvalue of $K = -\Delta_y + \frac12\langle y, Ay \rangle$ and let $\delta > 0$
be less than its distance to the rest of the spectrum of $K$. Then for all small $h > 0$ the
interval $\big(\lambda(x_0) + h(e - \delta), \lambda(x_0) + h(e + \delta)\big)$ contains exactly
one eigenvalue $E(h)$ of $H(h) = -h^2\Delta \otimes 1 + H_e(x)$, counted with multiplicity, and
there are real $a_j$ such that for every $J$,
$E(h) = \lambda(x_0) + he + \sum_{3 \le j \le J} a_j h^{j/2} + O(h^{(J+1)/2})$.

Source: M. Klein, A. Martinez, R. Seiler and X. P. Wang, *On the Born-Oppenheimer expansion for
polyatomic molecules*, Communications in Mathematical Physics 143 (1992), 607–639, abstract, read
through the publisher's landing page, which states expansions of eigenvalues to all orders in $h$
for a class of potentials that covers the Coulomb interaction;
https://doi.org/10.1007/bf02099269. T. Jecko, *On the mathematical treatment of the
Born-Oppenheimer approximation*, Journal of Mathematical Physics 55 (2014), 053504, §6,
pp. 18–19, which reports that Klein, Martinez, Seiler and Wang obtain, near the infimum of a
simple lowest electronic level, eigenvalues given by complete asymptotic expansions in powers of
$\epsilon^{1/2}$; numbers from arXiv:1303.5833v7; https://doi.org/10.1063/1.4870855. The cited
sources do not state the hypotheses (H1)–(H3) or the form of the expansion above; they are part
of the statement to prove. -/
public theorem_wanted born_oppenheimer_expansion {n : ℕ} {𝓗e : Type} [NormedAddCommGroup 𝓗e]
    [InnerProductSpace ℂ 𝓗e] [CompleteSpace 𝓗e] (He : (Fin n → ℝ) → 𝓗e →ₗ.[ℂ] 𝓗e)
    (hHe : ∀ x, IsSelfAdjoint (He x))
    (hbelow : ∃ c : ℝ, ∀ x (ψ : (He x).domain),
      c * ‖(ψ : 𝓗e)‖ ^ 2 ≤ (⟪(ψ : 𝓗e), He x ψ⟫_ℂ).re)
    (hH1 : IsLocallySmoothFamily He)
    (Ω : Set (Fin n → ℝ)) (hΩ : IsOpen Ω) (x₀ : Fin n → ℝ) (hx₀ : x₀ ∈ Ω)
    (lam : (Fin n → ℝ) → ℝ) (g : ℝ) (hg : 0 < g)
    (hH2 : ∀ x ∈ Ω, IsGLB (relSpectrum (He x) ⊤) (lam x) ∧
      lam x ∈ relSpectrum (He x) ⊤ ∧
      Module.finrank ℂ (relEigenspace (He x) ⊤ (lam x)) = 1 ∧
      ∀ E ∈ relSpectrum (He x) ⊤, E ≠ lam x → lam x + g ≤ E)
    (hmin : ∀ x ∈ Ω, x ≠ x₀ → lam x₀ < lam x) (hlam2 : ContDiffAt ℝ 2 lam x₀)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j =
      fderiv ℝ (fun y => fderiv ℝ lam y (Pi.single j 1)) x₀ (Pi.single i 1))
    (hApos : A.PosDef)
    (hconf : ∀ N ∈ 𝓝 x₀, ∃ ε > 0, ∀ x ∈ Ω \ N, lam x₀ + ε ≤ lam x)
    (hout : ∃ ε > 0, ∀ x ∉ Ω, ∀ E ∈ relSpectrum (He x) ⊤, lam x₀ + ε ≤ E)
    (Hh : ℝ → Lp 𝓗e 2 (volume : Measure (Fin n → ℝ)) →ₗ.[ℂ]
      Lp 𝓗e 2 (volume : Measure (Fin n → ℝ)))
    (hHh : ∀ h, 0 < h → IsFibredSchrodinger He h (Hh h))
    (K : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (Fin n → ℝ)))
    (hK : IsHarmonicOscillator A K)
    (e : ℝ) (he : e ∈ relDiscreteSpectrum K ⊤)
    (hesimple : Module.finrank ℂ (relEigenspace K ⊤ e) = 1)
    (δ : ℝ) (hδ : 0 < δ) (hδgap : ∀ e' ∈ relSpectrum K ⊤, e' ≠ e → δ < |e' - e|) :
    ∃ h₀ > 0, ∃ Eh : ℝ → ℝ,
      (∀ h, 0 < h → h < h₀ →
        relSpectrum (Hh h) ⊤ ∩ Set.Ioo (lam x₀ + h * (e - δ)) (lam x₀ + h * (e + δ)) =
          {Eh h} ∧
        Module.finrank ℂ (relEigenspace (Hh h) ⊤ (Eh h)) = 1) ∧
      ∃ a : ℕ → ℝ, ∀ J : ℕ, ∃ C : ℝ, ∀ h, 0 < h → h < h₀ →
        |Eh h - (lam x₀ + h * e + ∑ j ∈ Finset.Icc 3 J, a j * h ^ ((j : ℝ) / 2))| ≤
          C * h ^ (((J : ℝ) + 1) / 2)

end WantedExt.Chemistry.MolecularDynamics
