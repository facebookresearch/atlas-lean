/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Chemistry.MolecularDynamics.ClampedNuclei

/-!
# Two atoms with clamped nuclei

The Coulomb potential of a diatomic system with nuclei of charges $Z_A$ at the origin and $Z_B$
at $y \in \mathbb R^3$, the potentials of an ion and of two non-interacting atoms, the split of
the electrons between the two atoms, the closed span of product wavefunctions, and the
dipole–dipole function of the two atoms.

## Conventions

* Atomic units. The first $Z_A$ electrons belong to atom $A$ and the last $Z_B$ to atom $B$.
* In the configuration of two non-interacting atoms, each atom has its nucleus at the origin of
  its own electrons' coordinates.
* Division by $0$ gives $0$, so each Coulomb term $1/r$ is $0$ at $r = 0$.

## References

* I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
  Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, Eq. (1.3), and §3,
  Eq. (3.18); numbers from arXiv:1205.4652v2; https://doi.org/10.1002/cpa.21695.
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.MolecularDynamics

open MeasureTheory

/-- The nuclear charges $(Z_A, Z_B)$ of a diatomic system.

Source: derived here. -/
def diatomicNuclearCharges (ZA ZB : ℕ) : Fin 2 → ℝ :=
  ![(ZA : ℝ), (ZB : ℝ)]

/-- The nuclear positions $(0, y)$ of a diatomic system.

Source: derived here. -/
def diatomicNuclearPositions (y : Fin 3 → ℝ) : Fin 2 → Fin 3 → ℝ :=
  ![0, y]

/-- The clamped-nuclei potential of $Z_A + Z_B$ electrons in the field of a nucleus of charge
$Z_A$ at the origin and one of charge $Z_B$ at $y$, including the repulsion $Z_A Z_B / |y|$ of
the nuclei.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, Eq. (1.3) with two
nuclei, the electron mass and charge equal to $1$; numbers from arXiv:1205.4652v2;
https://doi.org/10.1002/cpa.21695. -/
def diatomicPotential (ZA ZB : ℕ) (y : Fin 3 → ℝ) (x : ElectronConfig (ZA + ZB)) : ℝ :=
  electronicPotential (diatomicNuclearCharges ZA ZB) (diatomicNuclearPositions y) x +
    nucleusNucleusRepulsion (diatomicNuclearCharges ZA ZB) (diatomicNuclearPositions y)

/-- The potential of $p$ electrons in the field of one nucleus of charge $Z$ at the origin: a
neutral atom when $p = Z$, an ion otherwise.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, Eq. (1.3) with one
nucleus, and the ions with $Z - n$ electrons named before Property (E); numbers from
arXiv:1205.4652v2; https://doi.org/10.1002/cpa.21695. -/
def ionPotential (Z p : ℕ) (x : ElectronConfig p) : ℝ :=
  electronicPotential ![(Z : ℝ)] ![0] x

/-- The positions of the first $Z_A$ electrons, those of atom $A$, in a configuration of
$Z_A + Z_B$ electrons.

Source: derived here. -/
def electronsA {ZA ZB : ℕ} (x : ElectronConfig (ZA + ZB)) : ElectronConfig ZA :=
  fun i => x (Fin.castAdd ZB i)

/-- The positions of the last $Z_B$ electrons, those of atom $B$, in a configuration of
$Z_A + Z_B$ electrons.

Source: derived here. -/
def electronsB {ZA ZB : ℕ} (x : ElectronConfig (ZA + ZB)) : ElectronConfig ZB :=
  fun j => x (Fin.natAdd ZA j)

/-- The potential of two non-interacting neutral atoms, each with its nucleus at the origin of
its own electrons' coordinates: the sum of the atomic potentials of the first $Z_A$ and the last
$Z_B$ electrons.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, the sum of the atomic
Hamiltonians of a decomposition into atoms, defined before Eq. (1.1); numbers from
arXiv:1205.4652v2; https://doi.org/10.1002/cpa.21695. -/
def uncoupledPotential (ZA ZB : ℕ) (x : ElectronConfig (ZA + ZB)) : ℝ :=
  ionPotential ZA ZA (electronsA x) + ionPotential ZB ZB (electronsB x)

/-- For subspaces $W_A$ of $L^2(\mathbb R^{3Z_A})$ and $W_B$ of $L^2(\mathbb R^{3Z_B})$, their
tensor product inside $L^2(\mathbb R^{3(Z_A + Z_B)})$: the closure of the span of the functions
equal almost everywhere to $\varphi_A(x_A)\,\varphi_B(x_B)$ with $\varphi_A \in W_A$,
$\varphi_B \in W_B$, where $x_A$ and $x_B$ are the positions of the first $Z_A$ and the last
$Z_B$ electrons.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §5, the tensor products of
atomic symmetry projections defined before Eq. (5.23); numbers from arXiv:1205.4652v2;
https://doi.org/10.1002/cpa.21695. -/
def tensorSubspace (ZA ZB : ℕ) (WA : Submodule ℂ (Lp ℂ 2 (volume : Measure (ElectronConfig ZA))))
    (WB : Submodule ℂ (Lp ℂ 2 (volume : Measure (ElectronConfig ZB)))) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (ElectronConfig (ZA + ZB)))) :=
  (Submodule.span ℂ {ψ : Lp ℂ 2 (volume : Measure (ElectronConfig (ZA + ZB))) |
    ∃ φA ∈ WA, ∃ φB ∈ WB,
      ⇑ψ =ᵐ[volume] fun x : ElectronConfig (ZA + ZB) =>
        φA (electronsA x) * φB (electronsB x)}).topologicalClosure

/-- For a unit vector $\hat y \in \mathbb R^3$, the dipole–dipole function
$f(x) = d_A \cdot d_B - 3 (d_A \cdot \hat y)(d_B \cdot \hat y)$, where $d_A$ is the sum of the
positions of the first $Z_A$ electrons and $d_B$ the sum of those of the last $Z_B$, each atom
centred at the origin of its own electrons' coordinates.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §3, Eq. (3.18); numbers from
arXiv:1205.4652v2; https://doi.org/10.1002/cpa.21695. -/
def dipoleDipole (ZA ZB : ℕ) (yhat : Fin 3 → ℝ) (x : ElectronConfig (ZA + ZB)) : ℝ :=
  let dA : Fin 3 → ℝ := fun a => ∑ i, electronsA x i a
  let dB : Fin 3 → ℝ := fun a => ∑ j, electronsB x j a
  (∑ a, dA a * dB a) - 3 * (∑ a, dA a * yhat a) * (∑ a, dB a * yhat a)

end Domains.Chemistry.MolecularDynamics
