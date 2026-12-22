/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.MolecularDynamics.ClampedNuclei

/-!
# Agmon–Combes–Thomas exponential decay of molecular bound states

An eigenfunction of a molecular electronic Hamiltonian whose eigenvalue $E$ lies below the
bottom $\Sigma$ of the essential spectrum decays exponentially: $e^{\alpha|x|}\psi \in L^2$ for
every $0 \le \alpha < \sqrt{2(\Sigma - E)}$, in atomic units.

## Conventions

* Atomic units. The Hamiltonian of $N$ electrons without spin in the field of $K$ clamped
  nuclei, $H = \sum_{i} \big(-\frac12\Delta_{x_i} - \sum_{A} Z_A/|x_i - R_A|\big) +
  \sum_{i<j} 1/|x_i - x_j|$, is its self-adjoint realization on $L^2(\mathbb R^{3N})$ from the
  smooth compactly supported functions.
* $|x|$ is the Euclidean norm on $\mathbb R^{3N}$, and $\Sigma$ is the greatest lower bound of
  the essential spectrum, defined as the spectrum minus the isolated eigenvalues of finite
  multiplicity.

## References

* J. M. Combes and L. Thomas, *Asymptotic behaviour of eigenfunctions for multiparticle
  Schrödinger operators*, Communications in Mathematical Physics 34 (1973), 251–270, abstract,
  read through the publisher's landing page; https://doi.org/10.1007/bf01646473.
* I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
  Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §2, Theorems 2.1 and 2.3;
  numbers from arXiv:1205.4652v2; https://doi.org/10.1002/cpa.21695.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.MolecularDynamics

open Domains.Chemistry.MolecularDynamics

open MeasureTheory

/-- **Combes–Thomas exponential decay.** Let $N \ge 1$, let $K$ nuclei of charges $Z_A > 0$ sit
at positions $R_A \in \mathbb R^3$, and let $H$ be the clamped-nuclei Hamiltonian of $N$
electrons on $L^2(\mathbb R^{3N})$, without spin or symmetry constraint, with $\Sigma$ the
greatest lower bound of its essential spectrum. If $\psi \ne 0$ lies in the domain of $H$ and
$H\psi = E\psi$ with $E < \Sigma$, then $e^{\alpha|x|}\psi(x)$ is square integrable for every
$\alpha$ with $0 \le \alpha < \sqrt{2(\Sigma - E)}$. Nothing is claimed for eigenvalues at or
above $\Sigma$.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §2, Theorem 2.3, crediting
J. M. Combes and L. Thomas, which states for the Hamiltonian of a neutral molecule the pointwise
bound $|\psi(x)| \le C e^{-\delta|x|}$ for every $\delta < \sqrt{\Sigma - E}$, and Theorem 2.1,
which identifies $\Sigma$; numbers
from arXiv:1205.4652v2; https://doi.org/10.1002/cpa.21695. J. M. Combes and L. Thomas,
*Asymptotic behaviour of eigenfunctions for multiparticle Schrödinger operators*,
Communications in Mathematical Physics 34 (1973), 251–270, abstract, read through the
publisher's landing page, which states that the decay rate depends on the distance from the
energy to the nearest threshold; https://doi.org/10.1007/bf01646473. The cited sources do not
state the range $\alpha < \sqrt{2(\Sigma - E)}$ for the kinetic energy $-\frac12\Delta$; it is
part of the statement to prove. -/
public theorem_wanted combes_thomas_exponential_decay (N K : ℕ) (hN : 1 ≤ N)
    (Z : Fin K → ℝ) (hZ : ∀ A, 0 < Z A) (R : Fin K → Fin 3 → ℝ)
    (H : Lp ℂ 2 (volume : Measure (ElectronConfig N)) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (ElectronConfig N)))
    (hH : IsSchrodingerOperator (electronicPotential Z R) H)
    (Sig : ℝ) (hSig : IsGLB (relEssentialSpectrum H ⊤) Sig)
    (E : ℝ) (hE : E < Sig) (ψ : H.domain) (hψ0 : ψ.1 ≠ 0)
    (hψ : H ψ = (E : ℂ) • ψ.1)
    (α : ℝ) (hα0 : 0 ≤ α) (hα : α < Real.sqrt (2 * (Sig - E))) :
    MemLp (fun x => (Real.exp (α * configNorm x) : ℂ) * ψ.1 x) 2 volume

end WantedExt.Chemistry.MolecularDynamics
