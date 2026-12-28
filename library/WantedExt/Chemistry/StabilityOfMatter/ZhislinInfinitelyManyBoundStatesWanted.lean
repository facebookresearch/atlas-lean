/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian

/-! # Zhislin's theorem on infinitely many bound states -/

@[expose] public section

namespace WantedExt.Chemistry.StabilityOfMatter

open Domains.Chemistry.StabilityOfMatter

/-- **Zhislin's theorem.** Hartree atomic units; the electrons are spinless fermions. Fix
$K \ge 1$ nuclei with real charges $Z_k > 0$ at pairwise distinct positions $R_k$, and let
$Z_{\mathrm{tot}} = \sum_k Z_k$. For $M \ge 1$ let $H_M$ be the clamped-nuclei electronic
Hamiltonian of $M$ electrons, nuclear repulsion included, on smooth compactly supported functions
antisymmetric under every exchange of two electrons, and $E_M = \inf \operatorname{spec} H_M$;
$E_0$ is the nuclear repulsion. If $N \ge 1$ and $N < Z_{\mathrm{tot}} + 1$, then $E_{N-1}$ is a
real number and the closure of $H_N$ has an infinite orthonormal family of eigenvectors whose
eigenvalues are all below $E_{N-1}$; moreover $E_N$ is a real number with $E_N < E_{N-1}$, and
$E_N$ is an eigenvalue of the closure of $H_N$.

Sources: M. Lewin, Geometric methods for nonlinear many-body quantum systems, J. Funct. Anal.
260 (2011), 3535–3595, §2.2, Example 2.7 and the paragraph on atoms and molecules after
Theorem 2.1 (numbers from arXiv:1009.2836v3), https://doi.org/10.1016/j.jfa.2010.11.017;
P. T. Nam, The ionization problem, EMS Newsletter 118 (December 2020), 22–27, §1, Theorem 1 and
the paragraph after it, for atoms, https://doi.org/10.4171/news/118/6; G. M. Zhislin, A study of
the spectrum of the Schrödinger operator for a system of several particles, Trudy Moskov. Mat.
Obšč. 9 (1960), 81–120 (not read; unverified). -/
public theorem_wanted zhislin_infinitelyManyBoundStates :
    ∀ (N K : ℕ) (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ), 1 ≤ N → 1 ≤ K →
      (∀ k, 0 < Z k) → Function.Injective R → (N : ℝ) < ∑ k, Z k + 1 →
      ∃ Eprev : ℝ, IsElectronicGroundEnergy .fermionic (N - 1) 1 Z R Eprev ∧
        (∃ (g : ℕ → WaveSpace N 1) (lam : ℕ → ℝ), Orthonormal ℂ g ∧ ∀ k, lam k < Eprev ∧
          IsEigenpair (electronicAdmissible .fermionic) (electronicAction Z R) (g k) (lam k)) ∧
        ∃ EN : ℝ, IsElectronicGroundEnergy .fermionic N 1 Z R EN ∧ EN < Eprev ∧
          ∃ f : WaveSpace N 1,
            IsEigenpair (electronicAdmissible .fermionic) (electronicAction Z R) f EN

end WantedExt.Chemistry.StabilityOfMatter
