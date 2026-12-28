/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.MolecularDynamics.ClampedNuclei
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Quantum molecular virial theorem

For a molecular ground state with clamped nuclei,
$2\langle T \rangle + \langle V \rangle = -\sum_A R_A \cdot \nabla_{R_A} E(R)$; at an
equilibrium geometry, $E = -\langle T \rangle = \frac12\langle V \rangle$.

## Conventions

* Atomic units. $N$ electrons carry spin and the wavefunctions are antisymmetric; the nuclei have
  charges $Z_A > 0$ and distinct positions $R_A$. The Hamiltonian $H(R) = T + V_R$ includes the
  repulsion of the nuclei, and $E(R)$ is the greatest lower bound of its spectrum on the
  antisymmetric subspace.
* $\langle V \rangle = \sum_s \int V_R(x)\, |\psi(x; s)|^2\,dx$, and
  $\langle T \rangle = \operatorname{Re}\langle \psi, H(R)\psi \rangle - \langle V \rangle$,
  which is $\langle \psi, T\psi \rangle$ for $\psi$ in the domain of $H(R)$. The integral of a
  function that is not integrable is $0$.
* $R_A \cdot \nabla_{R_A} E$ is $\sum_a R_{A,a}\, \partial E/\partial R_{A,a}$, where each
  partial derivative is the Fréchet derivative of $E$ applied to the unit vector of coordinate
  $a$ of nucleus $A$.

## References

* J. C. Slater, *The Virial and Molecular Structure*, The Journal of Chemical Physics 1 (1933),
  687–691, abstract, read through OpenAlex; https://doi.org/10.1063/1.1749227.
* W. H. E. Schwarz, G. Frenking and S. Pan, *Clarification of Some Bonding Concepts: Virial Theorem,
  Electron Pair Repulsion, and Rotational Barriers*, Journal of Computational Chemistry 46 (2025),
  e70085, §2.2, Eqs. (1) and (2a)–(2b) and the paragraphs after them, and §2.3, reference [9],
  crediting V. Fock, *Bemerkung zum Virialsatz*, Zeitschrift für Physik 63 (1930), 855–858,
  https://doi.org/10.1007/bf01339281, with the quantum virial theorem;
  https://doi.org/10.1002/jcc.70085.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.MolecularDynamics

open Domains.Chemistry.MolecularDynamics

open MeasureTheory
open scoped InnerProductSpace

/-- **Molecular virial theorem.** For $K$ nuclei of charges $Z_A > 0$ at distinct positions $R$
and $N$ electrons with spin on antisymmetric wavefunctions, suppose that the greatest lower
bound $E(R)$ of the spectrum of the clamped-nuclei Hamiltonian $H(R)$, including the repulsion
of the nuclei, is an eigenvalue with normalized antisymmetric eigenvector $\psi$, and that $E$
is differentiable at $R$. Then
$2\langle T \rangle + \langle V \rangle = -\sum_A R_A \cdot \nabla_{R_A} E(R)$; hence
$\langle T \rangle = -E(R) - \sum_A R_A \cdot \nabla_{R_A} E(R)$ and
$\langle V \rangle = 2E(R) + \sum_A R_A \cdot \nabla_{R_A} E(R)$, and at a critical point of $E$,
$2\langle T \rangle = -\langle V \rangle$ and $E(R) = -\langle T \rangle$.

Source: J. C. Slater, *The Virial and Molecular Structure*, The Journal of Chemical Physics 1
(1933), 687–691, abstract, read through OpenAlex, which states that for fixed nuclei the mean
kinetic energy of the electrons is minus the mean total energy plus a term from the virial of the
external force, derivable from the energy as a function of the nuclear positions;
https://doi.org/10.1063/1.1749227. W. H. E. Schwarz, G. Frenking and S. Pan, *Clarification of
Some Bonding Concepts: Virial Theorem, Electron Pair Repulsion, and Rotational Barriers*, Journal
of Computational Chemistry 46 (2025), e70085, §2.2, Eq. (1), $2T_e = r \cdot \partial V/\partial
r - R \cdot \partial E/\partial R$, with $r \cdot \partial V/\partial r = -V$ for Coulomb point
charges and the vanishing of $\partial E/\partial R$ at stationary structures (the paragraph
after it), and Eqs. (2a)–(2b), the formulas for the kinetic and potential energies in the case of
two centres, crediting V. Fock (1930) with the quantum virial theorem (§2.3, reference [9]);
https://doi.org/10.1002/jcc.70085. -/
public theorem_wanted quantum_molecular_virial (N K : ℕ) (Z : Fin K → ℝ) (hZ : ∀ A, 0 < Z A)
    (W : Submodule ℂ (Lp ℂ 2 (spinMeasure N))) (hW : ∀ ψ, ψ ∈ W ↔ IsAntisymmetricSpinWave ψ)
    (H : (Fin K → Fin 3 → ℝ) → Lp ℂ 2 (spinMeasure N) →ₗ.[ℂ] Lp ℂ 2 (spinMeasure N))
    (hH : ∀ R, Function.Injective R → IsSpinSchrodingerOperator
      (fun x => electronicPotential Z R x + nucleusNucleusRepulsion Z R) (H R))
    (E : (Fin K → Fin 3 → ℝ) → ℝ)
    (hE : ∀ R, Function.Injective R → IsGLB (relSpectrum (H R) W) (E R))
    (R : Fin K → Fin 3 → ℝ) (hR : Function.Injective R)
    (ψ : (H R).domain) (hψ : ψ ∈ relEigenspace (H R) W (E R))
    (hψn : ‖(ψ : Lp ℂ 2 (spinMeasure N))‖ = 1)
    (D : (Fin K → Fin 3 → ℝ) →L[ℝ] ℝ) (hD : HasFDerivAt E D R) :
    let Vexp : ℝ := ∫ z, (electronicPotential Z R z.1 + nucleusNucleusRepulsion Z R) *
      ‖(ψ : Lp ℂ 2 (spinMeasure N)) z‖ ^ 2 ∂(spinMeasure N)
    let Texp : ℝ := (⟪(ψ : Lp ℂ 2 (spinMeasure N)), H R ψ⟫_ℂ).re - Vexp
    let virial : ℝ := ∑ A, ∑ a, R A a * D (Pi.single A (Pi.single a 1))
    2 * Texp + Vexp = -virial ∧
      Texp = -E R - virial ∧
      Vexp = 2 * E R + virial ∧
      (D = 0 → 2 * Texp = -Vexp ∧ E R = -Texp)

end WantedExt.Chemistry.MolecularDynamics
