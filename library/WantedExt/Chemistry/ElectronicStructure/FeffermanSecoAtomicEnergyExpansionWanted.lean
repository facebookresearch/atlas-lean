/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.ElectronicStructure.ThomasFermi

/-! # Fefferman–Seco and Dirac–Schwinger $Z^{5/3}$ atomic energy asymptotics -/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

open MeasureTheory

/-- The Fefferman–Seco theorem, in the source's units: the kinetic energy of an electron is
$-\Delta$, and electrons have $q \ge 1$ spin states.

For integers $Z, N \ge 1$ and a spin assignment $\mathrm{spin} : \{0, \dots, N - 1\} \to
\{0, \dots, q - 1\}$, let $E(Z, q, N, \mathrm{spin})$ be the infimum of

$$\int_{(\mathbb R^3)^N}\Big(\sum_{i, a}|G_{(i, a)}(x)|^2 + \Big(\sum_{i<j}\frac1{|x_i - x_j|} -
\sum_i\frac Z{|x_i|}\Big)|\Psi(x)|^2\Big)dx$$

over complex functions $\Psi$ on $(\mathbb R^3)^N$ with
$\Psi(x \circ \sigma) = \operatorname{sgn}(\sigma)\Psi(x)$ for every permutation $\sigma$ of
the electrons that preserves the spin assignment, with weak derivatives $G_{(i, a)}$ in $L^2$
along the coordinate $a$ of electron $i$, and with $\int|\Psi|^2 = 1$; this is the quadratic
form of $\sum_i(-\Delta_{x_i} - Z/|x_i|) + \sum_{i<j}|x_i - x_j|^{-1}$, one nucleus of charge
$Z$ at the origin. Let $E(Z, q)$ be the infimum of $E(Z, q, N, \mathrm{spin})$ over all $N \ge 1$
and all spin assignments, taken as one infimum over all admissible energies.

A Thomas–Fermi solution is a pair of real functions $(\rho_1, V_1)$ on $\mathbb R^3$, each
depending only on $|x|$, with $\rho_1 \ge 0$, $\rho_1$ and $\rho_1^{5/3}$ integrable, and, for
every $x \neq 0$, $y \mapsto \rho_1(y)/|x - y|$ integrable, $V_1(x) < 0$, $\rho_1(x) > 0$,

$$V_1(x) = -\frac1{|x|} + \int\frac{\rho_1(y)}{|x - y|}\,dy, \qquad
\rho_1(x) = \frac1{6\pi^2}|V_1(x)|^{3/2}.$$

With $c_{\mathrm{TF}} = \frac35(6\pi^2)^{2/3}$, $c_{\mathrm D} = (81/(32\pi))^{1/3}$,

$$-c_0 = c_{\mathrm{TF}}\int\rho_1^{5/3} - \int\frac{\rho_1(x)}{|x|}\,dx +
\frac12\int\int\frac{\rho_1(x)\rho_1(y)}{|x - y|}\,dy\,dx, \qquad
c_1 = c_{\mathrm D}\int\rho_1^{4/3},$$

the theorem states that a Thomas–Fermi solution exists, and that for each $q \ge 1$ there are
constants $C$ and $Z_0$ such that for every Thomas–Fermi solution and every integer
$Z \ge Z_0$

$$\Big|E(Z, q) - \Big(-c_0q^{2/3}Z^{7/3} + \frac q8Z^2 - \Big(1 + \frac q9\Big)q^{1/3}c_1Z^{5/3}
\Big)\Big| \le C\,Z^{5/3 - 1/2835}.$$

Here an infimum of a set of reals that is empty or not bounded below, an integral of a function
that is not integrable, and a quotient by $0$ are $0$, and powers with real exponents are real
powers.

Source: C. L. Fefferman and L. A. Seco, *On the Dirac and Schwinger corrections to the
ground-state energy of an atom*, Advances in Mathematics 107 (1994), 1–185, section
"Computation of the Ground-State Energy", Eq. (1) with the definition of $E(Z, q)$ after it,
Eqs. (95)–(96) and the Main Theorem; numbers and pages from the authors' version hosted by
L. A. Seco, https://seco.risklab.ca/wp-content/uploads/2023/01/Dirac-Schwinger-correction.pdf;
https://doi.org/10.1006/aima.1994.1060. The source calls the solution of the Thomas–Fermi
equations a universal function and does not prove that it exists. -/
public theorem_wanted fefferman_seco_expansion (q : ℕ) (hq : 1 ≤ q) :
    let sectorEnergy : (Z N : ℕ) → ((Fin N → PhysicalSpace) → ℂ) →
        (Fin N × Fin 3 → (Fin N → PhysicalSpace) → ℂ) → ℝ := fun Z N Ψ G =>
      ∫ x, (∑ p, ‖G p x‖ ^ 2 +
        (electronRepulsion x - ∑ i, (Z : ℝ) / ‖x i‖) * ‖Ψ x‖ ^ 2)
    let E : ℕ → ℝ := fun Z => sInf {e : ℝ | ∃ (N : ℕ) (spin : Fin N → Fin q)
      (Ψ : (Fin N → PhysicalSpace) → ℂ) (G : Fin N × Fin 3 → (Fin N → PhysicalSpace) → ℂ), 1 ≤ N ∧
      (∀ σ : Equiv.Perm (Fin N), spin ∘ σ = spin → ∀ x,
        Ψ (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * Ψ x) ∧
      HasWeakL2Derivatives electronCoordinateDirection Ψ G ∧ ∫ x, ‖Ψ x‖ ^ 2 = 1 ∧
      e = sectorEnergy Z N Ψ G}
    let IsTFSolution : (PhysicalSpace → ℝ) → (PhysicalSpace → ℝ) → Prop := fun ρ V =>
      IsTFDensity ρ ∧ (∀ x y, ‖x‖ = ‖y‖ → ρ x = ρ y ∧ V x = V y) ∧
      ∀ x, x ≠ 0 → Integrable (fun y => ρ y / dist x y) ∧ V x < 0 ∧ 0 < ρ x ∧
        V x = -‖x‖⁻¹ + (∫ y, ρ y / dist x y) ∧
        ρ x = (1 / (6 * Real.pi ^ 2)) * |V x| ^ (3 / 2 : ℝ)
    let cTF : ℝ := (3 / 5) * (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ)
    let cD : ℝ := (81 / (32 * Real.pi)) ^ (1 / 3 : ℝ)
    (∃ ρ V, IsTFSolution ρ V) ∧
    ∃ C Z₀ : ℝ, ∀ ρ V, IsTFSolution ρ V → ∀ Z : ℕ, Z₀ ≤ Z →
      |E Z - (-(-(cTF * ∫ x, ρ x ^ (5 / 3 : ℝ)) + (∫ x, ρ x / ‖x‖) - directCoulombEnergy ρ ρ) *
          (q : ℝ) ^ (2 / 3 : ℝ) * (Z : ℝ) ^ (7 / 3 : ℝ) + (q : ℝ) / 8 * (Z : ℝ) ^ 2 -
        (1 + (q : ℝ) / 9) * (q : ℝ) ^ (1 / 3 : ℝ) * (cD * ∫ x, ρ x ^ (4 / 3 : ℝ)) *
          (Z : ℝ) ^ (5 / 3 : ℝ))| ≤
        C * (Z : ℝ) ^ (5 / 3 - 1 / 2835 : ℝ)

end WantedExt.Chemistry.ElectronicStructure
