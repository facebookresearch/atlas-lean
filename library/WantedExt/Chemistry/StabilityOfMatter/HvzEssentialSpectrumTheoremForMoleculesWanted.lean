/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian

/-! # HVZ theorem for molecular Hamiltonians -/

@[expose] public section

namespace WantedExt.Chemistry.StabilityOfMatter

open Domains.Chemistry.StabilityOfMatter

/-- **HVZ theorem.** Hartree atomic units; the electrons are spinless fermions. Fix $K \ge 1$
nuclei with charges $Z_k > 0$ at pairwise distinct positions $R_k$. For $M \ge 1$ let $H_M$ be
the clamped-nuclei electronic Hamiltonian of $M$ electrons, nuclear repulsion $U$ included, on
smooth compactly supported functions antisymmetric under every exchange of two electrons, and
$E_M = \inf \operatorname{spec} H_M$; put $E_0 = U$. The spectrum and the essential spectrum are
those defined by Weyl sequences of such functions. Call $E$ a discrete eigenvalue of $H_N$ if
$E$ is an eigenvalue of the closure of $H_N$, every other point of the spectrum is at distance
at least some $\delta > 0$ from $E$, and there is no infinite orthonormal family of
eigenvectors for $E$. Then for every $N \ge 1$, with $E_{N-1}$ and $E_N$ real numbers:

1. $\inf \sigma_{\mathrm{ess}}(H_N) = E_{N-1}$;
2. $E_N \le E_{N-1}$;
3. every point $E < E_{N-1}$ of the spectrum of $H_N$ is a discrete eigenvalue;
4. $E_N < E_{N-1}$ if and only if $E_N$ is a discrete eigenvalue of $H_N$;
5. if $K = 1$, then $\sigma_{\mathrm{ess}}(H_N) = [E_{N-1}, \infty)$.

Sources: M. Lewin, Geometric methods for nonlinear many-body quantum systems, J. Funct. Anal.
260 (2011), 3535–3595, §2.2, the setting (2.6)–(2.9), Example 2.7 and Theorem 2.1 with its
last sentence (numbers from arXiv:1009.2836v3), https://doi.org/10.1016/j.jfa.2010.11.017, for
clauses 1 and 4, without the nuclear repulsion, which shifts every $E_M$ alike; P. T. Nam,
The ionization problem in quantum mechanics, in The Physics and Mathematics of Elliott Lieb,
EMS Press, 2022, 93–120, §1, equations (1)–(4) and the paragraph on the HVZ theorem (numbers
from arXiv:2206.15393v1), https://doi.org/10.4171/90-2/34, for clauses 2 and 5, stated there
for an atom of integer nuclear charge and kinetic energy $-\Delta$; G. Teschl, Mathematical
Methods in Quantum Mechanics, Graduate Studies in Mathematics 99, American Mathematical
Society, 2009, §11.2, Theorem 11.2, p. 242, read in the author's online edition,
https://doi.org/10.1090/gsm/099, for clause 5 without the antisymmetry and with kinetic energy
$-\Delta$. The sources do not state clause 3 separately. W. Hunziker, On the spectra of
Schrödinger multiparticle Hamiltonians, Helv. Phys. Acta 39 (1966), 451–462
(not read; unverified). -/
public theorem_wanted hvz_essentialSpectrum :
    ∀ (N K : ℕ) (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ), 1 ≤ N → 1 ≤ K →
      (∀ k, 0 < Z k) → Function.Injective R →
      let adm : SpinWaveFn N 1 → Prop := electronicAdmissible .fermionic
      let act : SpinWaveFn N 1 → SpinWaveFn N 1 := electronicAction Z R
      let IsDiscreteEigenvalue : ℝ → Prop := fun E =>
        (∃ f : WaveSpace N 1, IsEigenpair adm act f E) ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ E' : ℝ, InSpectrum adm act E' → |E' - E| < δ → E' = E) ∧
        ¬ ∃ g : ℕ → WaveSpace N 1, Orthonormal ℂ g ∧ ∀ k, IsEigenpair adm act (g k) E
      ∃ Eprev EN : ℝ, IsElectronicGroundEnergy .fermionic (N - 1) 1 Z R Eprev ∧
        IsElectronicGroundEnergy .fermionic N 1 Z R EN ∧
        IsGLB {E : ℝ | InEssentialSpectrum adm act E} Eprev ∧
        EN ≤ Eprev ∧
        (∀ E : ℝ, E < Eprev → InSpectrum adm act E → IsDiscreteEigenvalue E) ∧
        (EN < Eprev ↔ IsDiscreteEigenvalue EN) ∧
        (K = 1 → {E : ℝ | InEssentialSpectrum adm act E} = Set.Ici Eprev)

end WantedExt.Chemistry.StabilityOfMatter
