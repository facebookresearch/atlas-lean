/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.MolecularDynamics.ClampedNuclei
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Hellmann–Feynman theorem for molecular forces

The derivative of an eigenvalue with respect to a parameter is the expectation value of the
derivative of the Hamiltonian; for a molecule, the force on each clamped nucleus is the
classical electrostatic force of the electron density and of the other nuclei.

## Conventions

* The inner product is conjugate-linear in its first argument.
* Atomic units. In the molecular statement $N$ electrons carry spin and the wavefunctions are
  antisymmetric; the nuclei have charges $Z_A > 0$ and distinct positions $R_A$. The energy of
  the electrons is the greatest lower bound $E_{\mathrm{el}}(R)$ of the spectrum on the
  antisymmetric subspace, and $E(R) = E_{\mathrm{el}}(R) + \sum_{A<B} Z_A Z_B/|R_A - R_B|$.
* The integral $Z_A \int \rho(x) (x - R_A)/|x - R_A|^3\,dx$ over the one-electron density
  $\rho$, normalized to $N$, is written as the equal expectation
  $\sum_s \int |\psi(x; s)|^2 \sum_i Z_A (x_i - R_A)/|x_i - R_A|^3\,dx$, one coordinate at a
  time. The integral of a function that is not integrable is $0$.
* The partial derivative of $E$ along coordinate $a$ of nucleus $A$ is its Fréchet derivative
  applied to the unit vector of that coordinate.

## References

* R. P. Feynman, *Forces in Molecules*, Physical Review 56 (1939), 340–343, abstract, read
  through OpenAlex; https://doi.org/10.1103/physrev.56.340.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.MolecularDynamics

open Domains.Chemistry.MolecularDynamics

open MeasureTheory Filter Topology
open scoped InnerProductSpace

/-- **Hellmann–Feynman theorem, abstract form.** Let $H_0$ be a self-adjoint operator on a
complex Hilbert space, $I \subseteq \mathbb R$ open, $\lambda_0 \in I$, and $V(\lambda)$ bounded
self-adjoint operators for $\lambda \in I$, differentiable in operator norm at $\lambda_0$ with
derivative $V'$. Suppose that for every $\lambda \in I$ the vector $\psi(\lambda)$ lies in the
domain of $H_0$, has norm $1$ and satisfies
$(H_0 + V(\lambda))\psi(\lambda) = E(\lambda)\psi(\lambda)$ with $E(\lambda)$ real, and that
$\psi$ is continuous at $\lambda_0$. Then $E$ is differentiable at $\lambda_0$ with
$E'(\lambda_0) = \langle \psi(\lambda_0), V'\psi(\lambda_0) \rangle$.

Source: R. P. Feynman, *Forces in Molecules*, Physical Review 56 (1939), 340–343, abstract, read
through OpenAlex, which states that the slope of the energy can be computed directly from
the forces; https://doi.org/10.1103/physrev.56.340. The cited sources do not state the
operator-theoretic form above; it is part of the statement to prove. -/
public theorem_wanted hellmann_feynman {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] (H₀ : 𝓗 →ₗ.[ℂ] 𝓗) (hH₀ : IsSelfAdjoint H₀)
    (I : Set ℝ) (hI : IsOpen I) (s₀ : ℝ) (hs₀ : s₀ ∈ I) (V : ℝ → 𝓗 →L[ℂ] 𝓗)
    (hV : ∀ l ∈ I, IsSelfAdjoint (V l)) (V' : 𝓗 →L[ℂ] 𝓗) (hV' : HasDerivAt V V' s₀)
    (E : ℝ → ℝ) (ψ : ℝ → 𝓗)
    (hψ : ∀ l ∈ I, ∃ hd : ψ l ∈ H₀.domain, H₀ ⟨ψ l, hd⟩ + V l (ψ l) = (E l : ℂ) • ψ l)
    (hψn : ∀ l ∈ I, ‖ψ l‖ = 1) (hψc : ContinuousAt ψ s₀) :
    HasDerivAt (fun l => (E l : ℂ)) ⟪ψ s₀, V' (ψ s₀)⟫_ℂ s₀

/-- **Hellmann–Feynman electrostatic theorem.** For $K$ nuclei of charges $Z_A > 0$ and $N$
electrons with spin on antisymmetric wavefunctions, let $H(R)$ be the clamped-nuclei
Hamiltonian at distinct nuclear positions $R$ and $E_{\mathrm{el}}(R)$ the greatest lower bound
of its spectrum on the antisymmetric subspace. Let $R^0$ be distinct positions and $\psi$ a
normalized antisymmetric eigenvector of $H(R^0)$ for the eigenvalue $E_{\mathrm{el}}(R^0)$, and
suppose that $E(R) = E_{\mathrm{el}}(R) + \sum_{A<B} Z_A Z_B/|R_A - R_B|$ is differentiable at
$R^0$. Then for every nucleus $A$,

$$-\nabla_{R_A} E(R^0) = Z_A \int \rho(x) \frac{x - R^0_A}{|x - R^0_A|^3}\,dx +
\sum_{B \ne A} Z_A Z_B \frac{R^0_A - R^0_B}{|R^0_A - R^0_B|^3},$$

where $\rho$ is the one-electron density of $\psi$.

Source: R. P. Feynman, *Forces in Molecules*, Physical Review 56 (1939), 340–343, abstract, read
through OpenAlex, which states that the force on a nucleus is the classical electrostatic
force exerted on it by the other nuclei and by the charge distribution of the electrons;
https://doi.org/10.1103/physrev.56.340. -/
public theorem_wanted hellmann_feynman_molecular_forces (N K : ℕ) (Z : Fin K → ℝ)
    (hZ : ∀ A, 0 < Z A) (W : Submodule ℂ (Lp ℂ 2 (spinMeasure N)))
    (hW : ∀ ψ, ψ ∈ W ↔ IsAntisymmetricSpinWave ψ)
    (H : (Fin K → Fin 3 → ℝ) → Lp ℂ 2 (spinMeasure N) →ₗ.[ℂ] Lp ℂ 2 (spinMeasure N))
    (hH : ∀ R, Function.Injective R →
      IsSpinSchrodingerOperator (electronicPotential Z R) (H R))
    (Eel : (Fin K → Fin 3 → ℝ) → ℝ)
    (hEel : ∀ R, Function.Injective R → IsGLB (relSpectrum (H R) W) (Eel R))
    (R₀ : Fin K → Fin 3 → ℝ) (hR₀ : Function.Injective R₀)
    (ψ : (H R₀).domain) (hψ : ψ ∈ relEigenspace (H R₀) W (Eel R₀))
    (hψn : ‖(ψ : Lp ℂ 2 (spinMeasure N))‖ = 1)
    (D : (Fin K → Fin 3 → ℝ) →L[ℝ] ℝ)
    (hD : HasFDerivAt (fun R => Eel R + nucleusNucleusRepulsion Z R) D R₀) :
    ∀ (A : Fin K) (a : Fin 3),
      -D (Pi.single A (Pi.single a 1)) =
        (∫ z, ‖(ψ : Lp ℂ 2 (spinMeasure N)) z‖ ^ 2 *
          ∑ i, Z A * (z.1 i a - R₀ A a) / distR3 (z.1 i) (R₀ A) ^ 3 ∂(spinMeasure N)) +
        ∑ B, if B ≠ A then Z A * Z B * (R₀ A a - R₀ B a) / distR3 (R₀ A) (R₀ B) ^ 3 else 0

end WantedExt.Chemistry.MolecularDynamics
