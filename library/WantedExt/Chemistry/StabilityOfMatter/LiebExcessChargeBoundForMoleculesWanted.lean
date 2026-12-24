/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian

/-! # Lieb's excess-charge bound $N < 2Z + K$ -/

@[expose] public section

namespace WantedExt.Chemistry.StabilityOfMatter

open Domains.Chemistry.StabilityOfMatter

/-- **Lieb's bound.** Hartree atomic units. Fix $K \ge 1$ nuclei with real charges $Z_k > 0$ at
pairwise distinct positions $R_k$, $Z = \sum_k Z_k$, and $q \ge 1$ spin states. For $N \ge 1$
let $H_N$ be the clamped-nuclei electronic Hamiltonian of $N$ electrons, nuclear repulsion
included, on the smooth compactly supported functions of one of three kinds: all of them, those
symmetric under every exchange of two electrons, or those antisymmetric under every such
exchange, where an exchange acts jointly on positions and spin labels. Let
$E_N = \inf \operatorname{spec} H_N$ on that space. If $E_N$ is an eigenvalue of the closure of
$H_N$, then $N < 2Z + K$.

Sources: E. H. Lieb, Bound on the maximum negative ionization of atoms and molecules, Phys. Rev.
A 29 (1984), 3018–3028, abstract (the bound $N_c < 2Z + K$ for molecules with static nuclei,
whatever the statistics), https://doi.org/10.1103/physreva.29.3018; P. T. Nam, The ionization
problem, EMS Newsletter 118 (December 2020), 22–27, §2, Theorem 4 and the sketch of Lieb's proof
after it, for atoms, https://doi.org/10.4171/news/118/6; E. H. Lieb and R. Seiringer, The
Stability of Matter in Quantum Mechanics, Cambridge University Press, 2009, Chapter 12,
pp. 221–232 (not read; unverified), https://doi.org/10.1017/cbo9780511819681. -/
public theorem_wanted lieb_excessChargeBound :
    ∀ (stat : ParticleStatistics) (N q K : ℕ) (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ) (EN : ℝ),
      1 ≤ N → 1 ≤ q → 1 ≤ K → (∀ k, 0 < Z k) → Function.Injective R →
      IsElectronicGroundEnergy stat N q Z R EN →
      (∃ f : WaveSpace N q, IsEigenpair (electronicAdmissible stat) (electronicAction Z R) f EN) →
      (N : ℝ) < 2 * ∑ k, Z k + K

end WantedExt.Chemistry.StabilityOfMatter
