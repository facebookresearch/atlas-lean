/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian

/-! # Kato's cusp conditions for molecular eigenfunctions -/

@[expose] public section

namespace WantedExt.Chemistry.StabilityOfMatter

open Domains.Chemistry.StabilityOfMatter

open MeasureTheory

/-- **Kato's cusp conditions.** Hartree atomic units, so that each electron has kinetic energy
$-\frac12\Delta$. Fix $q \ge 1$ spin states and $K$ nuclei with charges $Z_k > 0$ at pairwise
distinct positions $R_k$, and let $H_N$ be the clamped-nuclei electronic Hamiltonian of $N$
electrons on smooth compactly supported functions with no symmetry condition; it includes the
constant nuclear repulsion, so that $E$ below includes it too. Let $H_N \psi = E \psi$ for the
closure of $H_N$, with $\psi \ne 0$ in $L^2((\mathbb{R}^3 \times \{1, \dots, q\})^N)$. For a
function $h$ on $\mathbb{R}^3$ write

$$\langle h \rangle = \frac{1}{4\pi} \int_0^{\pi} \int_0^{2\pi} h(\omega(\theta, \phi))
  \sin\theta \, d\phi \, d\theta, \qquad
  \omega(\theta, \phi) = (\sin\theta\cos\phi, \sin\theta\sin\phi, \cos\theta),$$

for its mean over the unit sphere. Then $\psi$ agrees almost everywhere with a function whose
spin components are Lipschitz on $\mathbb{R}^{3N}$, still written $\psi$, and for every spin
component:

1. for an electron $i$, a nucleus $A$ and positions $x$ in which the electrons other than $i$
are pairwise distinct and away from all nuclei, the function
$r \mapsto \langle \omega \mapsto \psi(\dots, x_i = R_A + r\omega, \dots) \rangle$ has right
derivative $-Z_A \, \psi(\dots, x_i = R_A, \dots)$ at $r = 0$;
2. for electrons $i \ne j$, a point $X \in \mathbb{R}^3$ away from all nuclei and positions $x$
in which the electrons other than $i$ and $j$ are pairwise distinct, away from $X$ and away
from all nuclei, the function
$r \mapsto \langle \omega \mapsto \psi(\dots, x_i = X + \frac r2\omega, \dots,
x_j = X - \frac r2\omega, \dots) \rangle$ has right derivative
$\frac12 \, \psi(\dots, x_i = X, \dots, x_j = X, \dots)$ at $r = 0$.

Sources: S. Fournais, M. Hoffmann-Ostenhof, T. Hoffmann-Ostenhof and T. Ø. Sørensen, Non-isotropic
cusp conditions and regularity of the electron density of molecules at the nuclei, Ann. Henri
Poincaré 8 (2007), 731–748, arXiv:math-ph/0603019v1, §1, p. 2, crediting T. Kato (1957) with the
Lipschitz continuity of every eigenfunction of the clamped-nuclei Hamiltonian, written there as
$-\Delta + V$ without the nuclear repulsion and with no symmetry condition; S. Fournais,
M. Hoffmann-Ostenhof, T. Hoffmann-Ostenhof and T. Ø. Sørensen, Sharp regularity results for
Coulombic many-electron wave functions, Comm. Math. Phys. 255 (2005), 183–227,
arXiv:math-ph/0312060v1, §1.1, p. 2 and equation (1.7), p. 3, crediting Kato (1957) with the
analysis of eigenfunctions at two-particle coalescence points, and stating the cusp condition in the
form that $\nabla\psi - (\nabla F_2)\psi$ is Hölder continuous, with
$F_2 = -\frac12 \sum_{j, \ell} Z_\ell |x_j - X_\ell| + \frac14 \sum_{i < j} |x_i - x_j|$ for their
Hamiltonian $-\Delta + V$. The cited sources do not state the spherical-mean form of clauses 1 and
2, nor these constants for kinetic energy $-\frac12\Delta$; they are part of the target statement to
prove here. T. Kato, On the eigenfunctions of many-particle systems in quantum mechanics, Comm. Pure
Appl. Math. 10 (1957), 151–177 (not read; unverified), https://doi.org/10.1002/cpa.3160100201. -/
public theorem_wanted kato_cuspCondition :
    ∀ (N q K : ℕ) (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ) (f : WaveSpace N q) (E : ℝ),
      1 ≤ q → (∀ k, 0 < Z k) → Function.Injective R →
      IsEigenpair (electronicAdmissible .distinguishable) (electronicAction Z R) f E →
      let sphereMean : ((Fin 3 → ℝ) → ℂ) → ℂ := fun h =>
        (1 / (4 * Real.pi) : ℝ) • ∫ t in Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
          (Real.sin t.1 : ℂ) *
            h ![Real.sin t.1 * Real.cos t.2, Real.sin t.1 * Real.sin t.2, Real.cos t.1]
      ∃ ψ : SpinWaveFn N q, (⇑f =ᵐ[configMeasure N q] onConfig ψ) ∧
        (∀ σ, ∃ L, LipschitzWith L (ψ σ)) ∧
        (∀ (σ : SpinLabels N q) (i : Fin N) (A : Fin K) (x : ParticlePositions N),
          (∀ j, j ≠ i → ∀ k, x j ≠ R k) → (∀ j l, j ≠ i → l ≠ i → j ≠ l → x j ≠ x l) →
          HasDerivWithinAt
            (fun r : ℝ => sphereMean fun ω => ψ σ (Function.update x i (R A + r • ω)))
            (-(Z A : ℂ) * ψ σ (Function.update x i (R A))) (Set.Ici 0) 0) ∧
        (∀ (σ : SpinLabels N q) (i j : Fin N) (X : Fin 3 → ℝ) (x : ParticlePositions N), i ≠ j →
          (∀ k, X ≠ R k) → (∀ l, l ≠ i → l ≠ j → X ≠ x l ∧ ∀ k, x l ≠ R k) →
          (∀ l l', l ≠ i → l ≠ j → l' ≠ i → l' ≠ j → l ≠ l' → x l ≠ x l') →
          HasDerivWithinAt (fun r : ℝ => sphereMean fun ω =>
              ψ σ (Function.update (Function.update x i (X + (r / 2) • ω)) j (X - (r / 2) • ω)))
            ((1 / 2 : ℂ) * ψ σ (Function.update (Function.update x i X) j X)) (Set.Ici 0) 0)

end WantedExt.Chemistry.StabilityOfMatter
