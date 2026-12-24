/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Domains.Chemistry.ElectronicStructure.CoulombSystems

/-!
# Thomas–Fermi and Thomas–Fermi–von Weizsäcker energies

The Thomas–Fermi functional of an electron density $\rho \ge 0$ on $\mathbb R^3$ in the field
of clamped point nuclei, its infima at a fixed or at a bounded number of electrons, and the
Thomas–Fermi–von Weizsäcker functional and its minimizers, in Hartree atomic units with $q$ spin
states.

## Conventions

The integral of a function that is not integrable is $0$, the infimum of a set of reals that is
empty or not bounded below is $0$, $t^{5/3}$ and $t^{2/3}$ are real powers, and division by
$0$ gives $0$. The spin number $q$ is a natural number, and $q = 0$ makes the Thomas–Fermi
constant $\frac3{10}(6\pi^2/0)^{2/3} = 0$.

## References

* J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics 158
  (2003), 509–576, §1, Remark 1.3, and §4, Definition 4.1; numbers from
  arXiv:math-ph/0012026v3.
* E. H. Lieb, *Thomas-Fermi Theory*, in *Encyclopaedia of Mathematics*, Supplement II, Kluwer
  (2000), 455–457, Eq. (1) and the paragraph on the von Weizsäcker correction; numbers from
  arXiv:math-ph/0003040v1.
* R. D. Benguria and H. Siedentop, *Bound on the Excess Charge of Generalized
  Thomas-Fermi-Weizsäcker Functionals* (2025), §1, Eq. (1), and Appendix A; numbers from
  arXiv:2502.15444v1.
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.ElectronicStructure

open MeasureTheory

/-- The Thomas–Fermi constant $\gamma_q = \frac3{10}\big(6\pi^2/q\big)^{2/3}$ for $q$ spin
states and kinetic energy $-\frac12\Delta$; for $q = 2$ it is
$\frac3{10}(3\pi^2)^{2/3}$.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics
158 (2003), 509–576, §1, Remark 1.3, Eq. (8), the case $q = 2$;
https://doi.org/10.4007/annals.2003.158.509. The source does not state the case $q \neq 2$. -/
def thomasFermiConstant (q : ℕ) : ℝ :=
  (3 / 10) * (6 * Real.pi ^ 2 / q) ^ (2 / 3 : ℝ)

/-- A real function $\rho$ on $\mathbb R^3$ is an admissible Thomas–Fermi density: $\rho \ge 0$
everywhere, and $\rho$ and $\rho^{5/3}$ are integrable.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §4, Definition 4.1;
https://doi.org/10.4007/annals.2003.158.509. -/
def IsTFDensity (ρ : PhysicalSpace → ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ Integrable ρ ∧ Integrable (fun x => ρ x ^ (5 / 3 : ℝ))

/-- The Thomas–Fermi functional of a density $\rho$ for $q$ spin states and nuclei with charges
$Z_k$ at positions $R_k$, nuclear repulsion included:

$$\mathcal E^{\mathrm{TF}}(\rho) = \gamma_q\int\rho^{5/3} - \int V\rho + D(\rho, \rho) + U,$$

with $V(x) = \sum_k Z_k/|x - R_k|$, the direct Coulomb energy $D$ and
$U = \sum_{k<l} Z_kZ_l/|R_k - R_l|$.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics
158 (2003), 509–576, §4, Definition 4.1, with $q = 2$ and without $U$;
https://doi.org/10.4007/annals.2003.158.509. The source does not state the case $q \neq 2$ or
the nuclear repulsion. Several nuclei: E. H. Lieb and B. Simon, *The Thomas-Fermi theory of
atoms, molecules and solids*, Advances in Mathematics 23 (1977), 22–116, as cited in J. P.
Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics 158 (2003),
509–576, §4, first paragraph, reference [17] (not read; unverified). -/
def thomasFermiFunctional (q : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (ρ : PhysicalSpace → ℝ) : ℝ :=
  thomasFermiConstant q * (∫ x, ρ x ^ (5 / 3 : ℝ)) - (∫ x, nuclearPotential Z R x * ρ x) +
    directCoulombEnergy ρ ρ + nuclearRepulsion Z R

/-- The Thomas–Fermi energy $E^{\mathrm{TF}}(\lambda; Z_k, R_k)$ with $\lambda$ electrons: the
infimum of the Thomas–Fermi functional over admissible densities $\rho$ with
$\int\rho = \lambda$.

Source: E. H. Lieb and B. Simon, *The Thomas-Fermi theory of atoms, molecules and solids*,
Advances in Mathematics 23 (1977), 22–116, as cited in J. P. Solovej, *The ionization conjecture
in Hartree–Fock theory*, Annals of Mathematics 158 (2003), 509–576, §4, first paragraph,
reference [17] (not read; unverified). -/
def thomasFermiEnergy (q : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) (lam : ℝ) : ℝ :=
  sInf {E : ℝ | ∃ ρ, IsTFDensity ρ ∧ ∫ x, ρ x = lam ∧ E = thomasFermiFunctional q Z R ρ}

/-- The Thomas–Fermi energy with at most $\lambda$ electrons: the infimum of the Thomas–Fermi
functional over admissible densities $\rho$ with $\int\rho \le \lambda$.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §4, Theorem 4.2, Eq. (31), with $q = 2$ and without $U$;
https://doi.org/10.4007/annals.2003.158.509. -/
def relaxedThomasFermiEnergy (q : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (lam : ℝ) : ℝ :=
  sInf {E : ℝ | ∃ ρ, IsTFDensity ρ ∧ ∫ x, ρ x ≤ lam ∧ E = thomasFermiFunctional q Z R ρ}

/-- The neutral Thomas–Fermi energy $E^{\mathrm{TF}}(Z_1, \dots, Z_K; R_1, \dots, R_K)$: the
Thomas–Fermi energy with $\lambda = \sum_k Z_k$ electrons.

Source: E. H. Lieb and B. Simon, *The Thomas-Fermi theory of atoms, molecules and solids*,
Advances in Mathematics 23 (1977), 22–116, as cited in J. P. Solovej, *The ionization conjecture
in Hartree–Fock theory*, Annals of Mathematics 158 (2003), 509–576, §4, first paragraph,
reference [17] (not read; unverified). -/
def neutralTFEnergy (q : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) : ℝ :=
  thomasFermiEnergy q Z R (∑ k, Z k)

/-- The neutral atomic Thomas–Fermi energy $e(Z)$: the neutral Thomas–Fermi energy of one
nucleus of charge $Z$ at the origin.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §1, Remark 1.3, Eqs. (8)–(9), the case $q = 2$;
https://doi.org/10.4007/annals.2003.158.509. -/
def atomicTFEnergy (q : ℕ) (Z : ℝ) : ℝ :=
  neutralTFEnergy q (fun _ : Fin 1 => Z) (fun _ => 0)

/-- The pair $(u, g)$ is an admissible von Weizsäcker amplitude: $u \ge 0$ everywhere, and $u$,
viewed as a complex function, lies in $L^2$ and has the weak derivatives $g_a$ in $L^2$ along the
coordinate directions $e_a$ of $\mathbb R^3$, so that $u \in H^1(\mathbb R^3)$. The density is
$\rho = u^2$.

Source: R. L. Frank, P. T. Nam and H. Van Den Bosch, *The ionization conjecture in
Thomas-Fermi-Dirac-von Weizsäcker theory*, Communications on Pure and Applied Mathematics (2018),
§1, Eq. (1) (densities $\rho \ge 0$ with $\sqrt\rho \in H^1(\mathbb R^3)$); numbers from
arXiv:1606.07355v2; https://arxiv.org/abs/1606.07355. R. D. Benguria and H. Siedentop, *Bound on
the Excess Charge of Generalized Thomas-Fermi-Weizsäcker Functionals* (2025), §1, Eq. (1) (the
functional written in the square root $\psi \in H^1(\mathbb R^3; \mathbb R)$ of the density),
and Appendix A, §A.1 (a minimizer does not change sign); numbers from arXiv:2502.15444v1;
https://arxiv.org/abs/2502.15444. -/
def IsTFWAmplitude (u : PhysicalSpace → ℝ) (g : Fin 3 → PhysicalSpace → ℝ) : Prop :=
  (∀ x, 0 ≤ u x) ∧
    HasWeakL2Derivatives coordinateDirection (fun x => (u x : ℂ)) (fun a x => (g a x : ℂ))

/-- The Thomas–Fermi–von Weizsäcker functional of $\rho = u^2$, with von Weizsäcker constant
$A$, $q$ spin states and the weak gradient $g$ of $u$:

$$A\int\sum_a g_a^2 + \gamma_q\int\rho^{5/3} - \int V\rho + D(\rho, \rho) + U,$$

the Thomas–Fermi functional with the von Weizsäcker term $A\int|\nabla\sqrt\rho|^2$ added.

Source: R. D. Benguria and H. Siedentop, *Bound on the Excess Charge of Generalized
Thomas-Fermi-Weizsäcker Functionals* (2025), §1, Eqs. (1)–(2), with the classical power
$p = 5/3$ and $\gamma/p = \gamma_q$, without $U$; numbers from arXiv:2502.15444v1;
https://arxiv.org/abs/2502.15444. With $U$: E. H. Lieb, *Thomas-Fermi Theory*, in
*Encyclopaedia of Mathematics*, Supplement II, Kluwer (2000), 455–457, Eq. (1) (the Thomas–Fermi
functional of a molecule, $U$ included) and the paragraph on the von Weizsäcker correction (the
term $\mathrm{const}\int|\nabla\sqrt\rho|^2$ added to it); numbers from arXiv:math-ph/0003040v1;
https://arxiv.org/abs/math-ph/0003040. -/
def tfwFunctional (q : ℕ) (A : ℝ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (u : PhysicalSpace → ℝ) (g : Fin 3 → PhysicalSpace → ℝ) : ℝ :=
  A * (∫ x, ∑ a, g a x ^ 2) + thomasFermiConstant q * (∫ x, (u x ^ 2) ^ (5 / 3 : ℝ)) -
    (∫ x, nuclearPotential Z R x * u x ^ 2) +
      directCoulombEnergy (fun x => u x ^ 2) (fun x => u x ^ 2) + nuclearRepulsion Z R

/-- The pair $(u, g)$ minimizes the Thomas–Fermi–von Weizsäcker functional: it is an admissible
amplitude, and its functional is at most that of every admissible amplitude, with no constraint
on the electron number $\int u^2$.

Source: R. D. Benguria and H. Siedentop, *Bound on the Excess Charge of Generalized
Thomas-Fermi-Weizsäcker Functionals* (2025), §1, Eq. (1), and Eq. (9) and the sentence before it
(a minimizer $\psi$ of the functional on $H^1(\mathbb R^3; \mathbb R)$ and its particle number
$\int\psi^2$), and Appendix A, §A.1 (replacing $\psi$ by $|\psi|$ does not raise the
functional, and a minimizer is nonnegative or nonpositive); numbers from arXiv:2502.15444v1;
https://arxiv.org/abs/2502.15444. -/
def IsTFWMinimizer (q : ℕ) (A : ℝ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (u : PhysicalSpace → ℝ) (g : Fin 3 → PhysicalSpace → ℝ) : Prop :=
  IsTFWAmplitude u g ∧ ∀ u' g', IsTFWAmplitude u' g' →
    tfwFunctional q A Z R u g ≤ tfwFunctional q A Z R u' g'

end Domains.Chemistry.ElectronicStructure
