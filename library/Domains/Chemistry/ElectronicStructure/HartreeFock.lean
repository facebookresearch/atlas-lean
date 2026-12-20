/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Domains.Chemistry.ElectronicStructure.CoulombSystems

/-!
# Hartree–Fock energies

The Hartree–Fock functional of $N$ orthonormal spin orbitals in the field of clamped point
nuclei, its infimum, the quadratic form of the Fock operator, and the extension of the
functional to one-particle density matrices given by their spectral data, in Hartree atomic
units with $q$ spin states.

## Conventions

A spin orbital is a function $\varphi : \{0, \dots, q - 1\} \times \mathbb R^3 \to \mathbb C$,
written $\varphi(s, x)$; its weak derivatives along the coordinate directions $e_a$ of
$\mathbb R^3$ are carried as explicit functions. The integral of a function that is not
integrable is $0$, the infimum of a set of reals that is empty or not bounded below is $0$, the
sum of a series that does not converge is $0$, and division by $0$ gives $0$.

## References

* J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics 158
  (2003), 509–576, §3, Eqs. (24)–(30) and Definition 3.1; numbers from
  arXiv:math-ph/0012026v3.
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.ElectronicStructure

open MeasureTheory
open scoped ComplexConjugate

/-- The pair $(\varphi, G)$ is an admissible $N$-tuple of spin orbitals: each component
$\varphi_i(s, \cdot)$ has the weak derivatives $G_i(s, a)$ in $L^2$ along the coordinate
directions $e_a$, and the orbitals are orthonormal,
$\sum_s \int \overline{\varphi_i(s, x)}\,\varphi_j(s, x)\,dx = \delta_{ij}$.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §3, Eq. (24) and Theorem 3.11 (form domain
$H^1(\mathbb R^3; \mathbb C^2)$); https://doi.org/10.4007/annals.2003.158.509. -/
def IsOrthonormalOrbitals (q N : ℕ) (φ : Fin N → Fin q → PhysicalSpace → ℂ)
    (G : Fin N → Fin q → Fin 3 → PhysicalSpace → ℂ) : Prop :=
  (∀ i s, HasWeakL2Derivatives coordinateDirection (φ i s) (G i s)) ∧
    ∀ i j, ∑ s, ∫ x, conj (φ i s x) * φ j s x = if i = j then 1 else 0

/-- The density $\rho(x) = \sum_i\sum_s |\varphi_i(s, x)|^2$ of an $N$-tuple of spin orbitals.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §3, Eq. (26); https://doi.org/10.4007/annals.2003.158.509. -/
def orbitalDensity {q N : ℕ} (φ : Fin N → Fin q → PhysicalSpace → ℂ) (x : PhysicalSpace) : ℝ :=
  ∑ i, ∑ s, ‖φ i s x‖ ^ 2

/-- The $q \times q$ matrix kernel
$\gamma(x, y)_{s s'} = \sum_i \varphi_i(s, x)\,\overline{\varphi_i(s', y)}$ of an $N$-tuple of
spin orbitals.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §3, the kernel after Eq. (30);
https://doi.org/10.4007/annals.2003.158.509. -/
def orbitalKernel {q N : ℕ} (φ : Fin N → Fin q → PhysicalSpace → ℂ) (x y : PhysicalSpace)
    (s s' : Fin q) : ℂ :=
  ∑ i, φ i s x * conj (φ i s' y)

/-- The Hartree–Fock functional of spin orbitals $\varphi$ with weak derivatives $G$, for
nuclei with charges $Z_k$ at positions $R_k$:

$$\sum_{i,s}\int\Big(\frac12\sum_a|G_i(s, a)(x)|^2 - V(x)|\varphi_i(s, x)|^2\Big)dx +
\frac12\int\int\frac{\rho(x)\rho(y) - \sum_{s,s'}|\gamma(x, y)_{ss'}|^2}{|x - y|}\,dy\,dx + U,$$

with the density $\rho$ and kernel $\gamma$ of the orbitals, $V(x) = \sum_k Z_k/|x - R_k|$
and $U = \sum_{k<l} Z_kZ_l/|R_k - R_l|$.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics
158 (2003), 509–576, §3, Eqs. (26)–(28), one nucleus at the origin and two spin values;
https://doi.org/10.4007/annals.2003.158.509. Several nuclei: E. H. Lieb and B. Simon, *The
Hartree-Fock theory for Coulomb systems*, Communications in Mathematical Physics 53 (1977),
185–194, abstract (neutral atoms and molecules, positive ions);
https://doi.org/10.1007/bf01609845. The sources do not state the case $q \neq 2$. -/
def hartreeFockFunctional {q N K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (φ : Fin N → Fin q → PhysicalSpace → ℂ) (G : Fin N → Fin q → Fin 3 → PhysicalSpace → ℂ) : ℝ :=
  (∑ i, ∑ s, ∫ x, ((1 / 2) * ∑ a, ‖G i s a x‖ ^ 2 - nuclearPotential Z R x * ‖φ i s x‖ ^ 2)) +
    (1 / 2) * (∫ x, ∫ y, (orbitalDensity φ x * orbitalDensity φ y -
      ∑ s, ∑ s', ‖orbitalKernel φ x y s s'‖ ^ 2) / dist x y) + nuclearRepulsion Z R

/-- The Hartree–Fock energy $E^{\mathrm{HF}}(N)$: the infimum of the Hartree–Fock functional over
admissible $N$-tuples of spin orbitals.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §3, Definition 3.1, one nucleus and two spin values;
https://doi.org/10.4007/annals.2003.158.509. -/
def hartreeFockEnergy (q N : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) : ℝ :=
  sInf {E : ℝ | ∃ φ G, IsOrthonormalOrbitals q N φ G ∧ E = hartreeFockFunctional Z R φ G}

/-- The pair $(\varphi, G)$ is a Hartree–Fock minimizer: an admissible $N$-tuple whose
Hartree–Fock functional equals $E^{\mathrm{HF}}(N)$.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §3, Definition 3.1; https://doi.org/10.4007/annals.2003.158.509. -/
def IsHartreeFockMinimizer (q N : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (φ : Fin N → Fin q → PhysicalSpace → ℂ) (G : Fin N → Fin q → Fin 3 → PhysicalSpace → ℂ) :
    Prop :=
  IsOrthonormalOrbitals q N φ G ∧ hartreeFockFunctional Z R φ G = hartreeFockEnergy q N Z R

/-- The form $\langle\psi, F_\gamma\chi\rangle$ of the Fock operator
$F_\gamma = -\frac12\Delta - V + \rho * |\cdot|^{-1} - K_\gamma$ built from spin orbitals
$\varphi$ with density $\rho$ and kernel $\gamma$, where
$(K_\gamma f)(x) = \int \gamma(x, y) f(y)/|x - y|\,dy$, between spinors $\psi$ and $\chi$, the
latter with weak derivatives $G_\chi$:

$$\sum_s\int\Big(\frac12\sum_a\overline{\partial_a\psi(s, x)}\,G_\chi(s, a)(x) +
\Big(-V(x) + \int\frac{\rho(y)}{|x - y|}dy\Big)\overline{\psi(s, x)}\,\chi(s, x)\Big)dx -
\sum_{s, s'}\int\int\frac{\overline{\psi(s, x)}\,\gamma(x, y)_{ss'}\,\chi(s', y)}{|x - y|}
\,dy\,dx,$$

where $\partial_a\psi$ is the classical derivative of $\psi$ along $e_a$.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §3, Eq. (30), one nucleus and two spin values;
https://doi.org/10.4007/annals.2003.158.509. -/
def fockForm {q N K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (φ : Fin N → Fin q → PhysicalSpace → ℂ) (ψ χ : Fin q → PhysicalSpace → ℂ)
    (Gχ : Fin q → Fin 3 → PhysicalSpace → ℂ) : ℂ :=
  (∑ s, ∫ x, ((1 / 2 : ℂ) * ∑ a, conj (fderiv ℝ (ψ s) x (coordinateDirection a)) * Gχ s a x +
    ((-nuclearPotential Z R x + ∫ y, orbitalDensity φ y / dist x y : ℝ) : ℂ) *
      (conj (ψ s x) * χ s x))) -
    ∑ s, ∑ s', ∫ x, ∫ y, conj (ψ s x) * orbitalKernel φ x y s s' * χ s' y / (dist x y : ℂ)

/-- The triple $(w, f, G)$ gives an admissible one-particle density matrix
$\gamma = \sum_j w_j|f_j\rangle\langle f_j|$ of trace $N$: the spin orbitals $f_j$,
$j \in \mathbb N$, have the weak derivatives $G_j$ in $L^2$ and are orthonormal,
$0 \le w_j \le 1$, the series $\sum_j w_j$ converges to $N$, and the kinetic series
$\sum_j w_j\sum_{s, a}\int|G_j(s, a)|^2$ converges.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §3, the paragraph after Theorem 3.8 and Theorem 3.10;
https://doi.org/10.4007/annals.2003.158.509. -/
def IsAdmissibleDensityMatrix (q N : ℕ) (w : ℕ → ℝ) (f : ℕ → Fin q → PhysicalSpace → ℂ)
    (G : ℕ → Fin q → Fin 3 → PhysicalSpace → ℂ) : Prop :=
  (∀ j s, HasWeakL2Derivatives coordinateDirection (f j s) (G j s)) ∧
    (∀ i j, ∑ s, ∫ x, conj (f i s x) * f j s x = if i = j then 1 else 0) ∧
    (∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧ HasSum w (N : ℝ) ∧
    Summable (fun j => w j * ∑ s, ∑ a, ∫ x, ‖G j s a x‖ ^ 2)

/-- The density $\rho_\gamma(x) = \sum_j w_j\sum_s|f_j(s, x)|^2$ of
$\gamma = \sum_j w_j|f_j\rangle\langle f_j|$.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §3, Eq. (26); https://doi.org/10.4007/annals.2003.158.509. -/
def densityMatrixDensity {q : ℕ} (w : ℕ → ℝ) (f : ℕ → Fin q → PhysicalSpace → ℂ)
    (x : PhysicalSpace) :
    ℝ :=
  ∑' j, w j * ∑ s, ‖f j s x‖ ^ 2

/-- The kernel $\gamma(x, y)_{ss'} = \sum_j w_j f_j(s, x)\,\overline{f_j(s', y)}$ of
$\gamma = \sum_j w_j|f_j\rangle\langle f_j|$.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §3, Eq. (28); https://doi.org/10.4007/annals.2003.158.509. -/
def densityMatrixKernel {q : ℕ} (w : ℕ → ℝ) (f : ℕ → Fin q → PhysicalSpace → ℂ)
    (x y : PhysicalSpace)
    (s s' : Fin q) : ℂ :=
  ∑' j, (w j : ℂ) * f j s x * conj (f j s' y)

/-- The Hartree–Fock functional of $\gamma = \sum_j w_j|f_j\rangle\langle f_j|$:

$$\sum_j w_j\sum_s\int\frac12\sum_a|G_j(s, a)|^2 - \int V\rho_\gamma +
\frac12\int\int\frac{\rho_\gamma(x)\rho_\gamma(y) - \sum_{s,s'}|\gamma(x, y)_{ss'}|^2}{|x - y|}
\,dy\,dx + U.$$

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §3, Eqs. (26)–(28) and the paragraph after Theorem 3.8, one
nucleus and two spin values; https://doi.org/10.4007/annals.2003.158.509. -/
def extendedHartreeFockFunctional {q K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (w : ℕ → ℝ) (f : ℕ → Fin q → PhysicalSpace → ℂ) (G : ℕ → Fin q → Fin 3 → PhysicalSpace → ℂ) :
    ℝ :=
  (∑' j, w j * ∑ s, ∫ x, (1 / 2) * ∑ a, ‖G j s a x‖ ^ 2) -
    (∫ x, nuclearPotential Z R x * densityMatrixDensity w f x) +
    (1 / 2) * (∫ x, ∫ y, (densityMatrixDensity w f x * densityMatrixDensity w f y -
      ∑ s, ∑ s', ‖densityMatrixKernel w f x y s s'‖ ^ 2) / dist x y) + nuclearRepulsion Z R

/-- The infimum of the Hartree–Fock functional over admissible one-particle density matrices of
trace $N$.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §3, Theorem 3.10, the right-hand infimum;
https://doi.org/10.4007/annals.2003.158.509. -/
def extendedHartreeFockEnergy (q N : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) : ℝ :=
  sInf {E : ℝ | ∃ w f G, IsAdmissibleDensityMatrix q N w f G ∧
    E = extendedHartreeFockFunctional Z R w f G}

end Domains.Chemistry.ElectronicStructure
