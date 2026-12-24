/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.MolecularDynamics.DiatomicSystems

/-!
# Lieb–Thirring and Anapolitanos–Sigal van der Waals attraction between neutral atoms

Two neutral atoms with clamped nuclei attract at large separation $R = |y|$: the interaction
energy is at most $-cR^{-6}$ (Lieb–Thirring), and, for atoms with nondegenerate ground states
when moving electrons from one atom to the other costs energy, it equals
$-\sigma R^{-6} + O(R^{-7})$ with an explicit $\sigma > 0$ (Anapolitanos–Sigal).

## Conventions

* Atomic units. Atom $A$ has nuclear charge $Z_A$ at the origin and atom $B$ charge $Z_B$ at
  $y$; of the $Z_A + Z_B$ electrons, the first $Z_A$ belong to $A$ and the last $Z_B$ to $B$ in
  the configuration of two non-interacting atoms, where each atom has its nucleus at the origin
  of its own electrons' coordinates.
* Ground-state energies are greatest lower bounds of spectra on the relevant subspaces.
* The Lieb–Thirring statement is for electrons with spin on antisymmetric wavefunctions. The
  Anapolitanos–Sigal statement is for antisymmetric functions of the positions alone, without
  spin, and includes every ion: $p$ electrons around nucleus $A$ and $q = Z_A + Z_B - p$ around
  nucleus $B$, for $p \ne Z_A$.
* The constant $\sigma$ is $\langle \Phi, \chi \rangle$, where $\Phi = f\,\psi_A \otimes \psi_B$
  for the dipole–dipole function $f$ and $\chi$ solves
  $(H_A \otimes 1 + 1 \otimes H_B - E_A - E_B)\chi = \Phi - \beta\,\psi_A \otimes \psi_B$ with
  $\beta = \langle \psi_A \otimes \psi_B, \Phi \rangle$, in the orthogonal complement of
  $\psi_A \otimes \psi_B$ within the tensor product of the two antisymmetric subspaces.

## References

* E. H. Lieb and W. E. Thirring, *Universal nature of van der Waals forces for Coulomb systems*,
  Physical Review A 34 (1986), 40–46, abstract, read through OpenAlex;
  https://doi.org/10.1103/physreva.34.40.
* I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
  Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, Eqs. (1.1)–(1.4),
  Property (E), Theorem 1.1 and Condition (D), §3, Eqs. (3.17)–(3.18), and §5, Lemma 5.4 and
  Eq. (5.25); numbers from arXiv:1205.4652v2; https://doi.org/10.1002/cpa.21695.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.MolecularDynamics

open Domains.Chemistry.MolecularDynamics

open MeasureTheory Filter Topology
open scoped InnerProductSpace

/-- **Lieb–Thirring van der Waals bound.** Let $Z_A, Z_B \ge 1$. Let $E(y)$ be the greatest
lower bound of the spectrum, on antisymmetric wavefunctions with spin, of the Hamiltonian of
$Z_A + Z_B$ electrons in the field of a nucleus of charge $Z_A$ at the origin and one of charge
$Z_B$ at $y \ne 0$, including the repulsion of the nuclei, and let $E_A$, $E_B$ be the
ground-state energies of the two neutral atoms, also with spin on antisymmetric wavefunctions.
Then there are $c > 0$ and $R_0 > 0$ with $E(y) - E_A - E_B \le -c|y|^{-6}$ whenever
$|y| \ge R_0$.

Source: E. H. Lieb and W. E. Thirring, *Universal nature of van der Waals forces for Coulomb
systems*, Physical Review A 34 (1986), 40–46, abstract, read through OpenAlex, which states the
bound $-cR^{-6}$ for suitably oriented neutral molecules at separations larger than the sum of
their diameters, for any statistics of the particles; https://doi.org/10.1103/physreva.34.40.
The case of two atoms, whose energies do not depend on orientation, is the one stated here. -/
public theorem_wanted lieb_thirring_van_der_waals (ZA ZB : ℕ) (hZA : 0 < ZA) (hZB : 0 < ZB)
    (W : Submodule ℂ (Lp ℂ 2 (spinMeasure (ZA + ZB))))
    (hW : ∀ ψ, ψ ∈ W ↔ IsAntisymmetricSpinWave ψ)
    (WA : Submodule ℂ (Lp ℂ 2 (spinMeasure ZA))) (hWA : ∀ ψ, ψ ∈ WA ↔ IsAntisymmetricSpinWave ψ)
    (WB : Submodule ℂ (Lp ℂ 2 (spinMeasure ZB))) (hWB : ∀ ψ, ψ ∈ WB ↔ IsAntisymmetricSpinWave ψ)
    (H : (Fin 3 → ℝ) →
      Lp ℂ 2 (spinMeasure (ZA + ZB)) →ₗ.[ℂ] Lp ℂ 2 (spinMeasure (ZA + ZB)))
    (hH : ∀ y, y ≠ 0 → IsSpinSchrodingerOperator (diatomicPotential ZA ZB y) (H y))
    (HA : Lp ℂ 2 (spinMeasure ZA) →ₗ.[ℂ] Lp ℂ 2 (spinMeasure ZA))
    (hHA : IsSpinSchrodingerOperator (ionPotential ZA ZA) HA)
    (HB : Lp ℂ 2 (spinMeasure ZB) →ₗ.[ℂ] Lp ℂ 2 (spinMeasure ZB))
    (hHB : IsSpinSchrodingerOperator (ionPotential ZB ZB) HB)
    (E : (Fin 3 → ℝ) → ℝ) (hE : ∀ y, y ≠ 0 → IsGLB (relSpectrum (H y) W) (E y))
    (EA EB : ℝ) (hEA : IsGLB (relSpectrum HA WA) EA) (hEB : IsGLB (relSpectrum HB WB) EB) :
    ∃ c > 0, ∃ R₀ > 0, ∀ y : Fin 3 → ℝ, R₀ ≤ distR3 y 0 →
      E y - EA - EB ≤ -c / distR3 y 0 ^ 6

/-- **Anapolitanos–Sigal van der Waals asymptotics.** Let $Z_A, Z_B \ge 1$ and work on
antisymmetric functions of the electron positions, without spin. Let $H(y)$ be the Hamiltonian of
$Z_A + Z_B$ electrons with nuclei of charges $Z_A$ at the origin and $Z_B$ at $y \ne 0$,
including the repulsion of the nuclei, and $E(y)$ the greatest lower bound of its spectrum on
the antisymmetric subspace. Let $H_A$, $H_B$ be the atomic Hamiltonians with ground-state
energies $E_A$, $E_B$ on their antisymmetric subspaces, and suppose that

* (Condition (D)) the eigenspaces of $E_A$ and $E_B$ there are one-dimensional, spanned by
  normalized $\psi_A$ and $\psi_B$;
* (Property (E)) for every split of the $Z_A + Z_B$ electrons into $p \ne Z_A$ around nucleus
  $A$ and $q = Z_A + Z_B - p$ around nucleus $B$, the ground-state energies $E_{A,p}$, $E_{B,q}$
  of the two ions on their antisymmetric subspaces satisfy $E_A + E_B < E_{A,p} + E_{B,q}$.

Let $H_A \otimes 1 + 1 \otimes H_B$ be the Hamiltonian of the two non-interacting atoms. Then
there is $\sigma > 0$ such that for every unit vector $\hat y$, with $f$ the dipole–dipole
function in the direction $\hat y$, the function $\Phi = f\,\psi_A \otimes \psi_B$ is square
integrable and $\sigma = \langle \Phi, \chi \rangle$ for some $\chi$ in the domain of
$H_A \otimes 1 + 1 \otimes H_B$ that lies in the tensor product of the two antisymmetric
subspaces, is orthogonal to $\psi_A \otimes \psi_B$, and solves
$(H_A \otimes 1 + 1 \otimes H_B - E_A - E_B)\chi = \Phi - \beta\,\psi_A \otimes \psi_B$ with
$\beta = \langle \psi_A \otimes \psi_B, \Phi \rangle$; and there are $C$ and $R_0 > 0$ with
$\big|E(y) - E_A - E_B + \sigma|y|^{-6}\big| \le C|y|^{-7}$ whenever $|y| \ge R_0$.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, Theorem 1.1, the case
of two atoms on purely antisymmetric functions, with Property (E), Condition (D) and
Eqs. (1.1)–(1.4), and the constant of Lemma 5.4, Eq. (5.25), with the dipole–dipole function of
Eq. (3.18); numbers from arXiv:1205.4652v2; https://doi.org/10.1002/cpa.21695. The source
proves that the law holds if and only if Property (E) holds; only the implication from
Property (E) is stated here. -/
public theorem_wanted anapolitanos_sigal_van_der_waals (ZA ZB : ℕ) (hZA : 0 < ZA) (hZB : 0 < ZB)
    (WA : Submodule ℂ (Lp ℂ 2 (volume : Measure (ElectronConfig ZA))))
    (hWA : ∀ ψ, ψ ∈ WA ↔ IsAntisymmetricWave ψ)
    (WB : Submodule ℂ (Lp ℂ 2 (volume : Measure (ElectronConfig ZB))))
    (hWB : ∀ ψ, ψ ∈ WB ↔ IsAntisymmetricWave ψ)
    (W : Submodule ℂ (Lp ℂ 2 (volume : Measure (ElectronConfig (ZA + ZB)))))
    (hW : ∀ ψ, ψ ∈ W ↔ IsAntisymmetricWave ψ)
    (H : (Fin 3 → ℝ) → Lp ℂ 2 (volume : Measure (ElectronConfig (ZA + ZB))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (ElectronConfig (ZA + ZB))))
    (hH : ∀ y, y ≠ 0 → IsSchrodingerOperator (diatomicPotential ZA ZB y) (H y))
    (HA : Lp ℂ 2 (volume : Measure (ElectronConfig ZA)) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (ElectronConfig ZA)))
    (hHA : IsSchrodingerOperator (ionPotential ZA ZA) HA)
    (HB : Lp ℂ 2 (volume : Measure (ElectronConfig ZB)) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (ElectronConfig ZB)))
    (hHB : IsSchrodingerOperator (ionPotential ZB ZB) HB)
    (HAB : Lp ℂ 2 (volume : Measure (ElectronConfig (ZA + ZB))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (ElectronConfig (ZA + ZB))))
    (hHAB : IsSchrodingerOperator (uncoupledPotential ZA ZB) HAB)
    (E : (Fin 3 → ℝ) → ℝ) (hE : ∀ y, y ≠ 0 → IsGLB (relSpectrum (H y) W) (E y))
    (EA EB : ℝ) (hEA : IsGLB (relSpectrum HA WA) EA) (hEB : IsGLB (relSpectrum HB WB) EB)
    (hDA : Module.finrank ℂ (relEigenspace HA WA EA) = 1)
    (hDB : Module.finrank ℂ (relEigenspace HB WB EB) = 1)
    (hion : ∀ p q : ℕ, p + q = ZA + ZB → p ≠ ZA →
      ∀ (Wp : Submodule ℂ (Lp ℂ 2 (volume : Measure (ElectronConfig p))))
        (Wq : Submodule ℂ (Lp ℂ 2 (volume : Measure (ElectronConfig q)))),
      (∀ ψ, ψ ∈ Wp ↔ IsAntisymmetricWave ψ) → (∀ ψ, ψ ∈ Wq ↔ IsAntisymmetricWave ψ) →
      ∀ (Hp : Lp ℂ 2 (volume : Measure (ElectronConfig p)) →ₗ.[ℂ]
          Lp ℂ 2 (volume : Measure (ElectronConfig p)))
        (Hq : Lp ℂ 2 (volume : Measure (ElectronConfig q)) →ₗ.[ℂ]
          Lp ℂ 2 (volume : Measure (ElectronConfig q))),
      IsSchrodingerOperator (ionPotential ZA p) Hp → IsSchrodingerOperator (ionPotential ZB q) Hq →
      ∀ EAp EBq : ℝ, IsGLB (relSpectrum Hp Wp) EAp → IsGLB (relSpectrum Hq Wq) EBq →
        EA + EB < EAp + EBq)
    (ψA : HA.domain) (hψA : ψA ∈ relEigenspace HA WA EA) (hψAn : ‖ψA.1‖ = 1)
    (ψB : HB.domain) (hψB : ψB ∈ relEigenspace HB WB EB) (hψBn : ‖ψB.1‖ = 1)
    (ψAB : Lp ℂ 2 (volume : Measure (ElectronConfig (ZA + ZB))))
    (hψAB : ⇑ψAB =ᵐ[volume] fun x : ElectronConfig (ZA + ZB) =>
      ψA.1 (electronsA x) * ψB.1 (electronsB x)) :
    ∃ σ : ℝ, 0 < σ ∧
      (∀ yhat : Fin 3 → ℝ, distR3 yhat 0 = 1 →
        ∃ Φ : Lp ℂ 2 (volume : Measure (ElectronConfig (ZA + ZB))),
          ⇑Φ =ᵐ[volume] (fun x : ElectronConfig (ZA + ZB) =>
            (dipoleDipole ZA ZB yhat x : ℂ) * ψAB x) ∧
          ∃ χ : HAB.domain, χ.1 ∈ tensorSubspace ZA ZB WA WB ∧ ⟪ψAB, χ.1⟫_ℂ = 0 ∧
            HAB χ - ((EA + EB : ℝ) : ℂ) • χ.1 = Φ - ⟪ψAB, Φ⟫_ℂ • ψAB ∧
            ⟪Φ, χ.1⟫_ℂ = (σ : ℂ)) ∧
      ∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ y : Fin 3 → ℝ, R₀ ≤ distR3 y 0 →
        |E y - EA - EB + σ / distR3 y 0 ^ 6| ≤ C / distR3 y 0 ^ 7

end WantedExt.Chemistry.MolecularDynamics
