/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian

/-! # Dyson–Lenard and Lieb–Thirring stability of matter -/

@[expose] public section

namespace WantedExt.Chemistry.StabilityOfMatter

open Domains.Chemistry.StabilityOfMatter

/-- **Stability of matter.** Hartree atomic units. Fix $q \ge 1$ spin states and
$\bar Z > 0$. There is a real number $C$ with the following two properties.

1. For all $N, K \ge 1$, charges $0 < Z_k \le \bar Z$ and pairwise distinct positions
$R_1, \dots, R_K \in \mathbb{R}^3$, let $H_N(R)$ be the clamped-nuclei electronic Hamiltonian of
$N$ electrons, nuclear repulsion included. Every smooth compactly supported $\psi$ of the $N$
electrons that is antisymmetric under the joint exchange of the positions and spin labels of
two electrons satisfies $\langle \psi, H_N(R) \psi \rangle \ge -C (N + K) \|\psi\|^2$.
2. For all $N, K \ge 1$, charges $0 < Z_k \le \bar Z$ and masses $M_k > 0$, let $H$ be the
Hamiltonian of $N$ electrons and $K$ mobile nuclei of masses $M_k$ and charges $Z_k$, with all
Coulomb pairs interacting. Every particle, nuclei included, carries one of $q$ spin labels, on
which $H$ does not act. Every smooth compactly supported $\psi$ that is antisymmetric under the
joint exchange of the positions and spin labels of two electrons, with no condition on the
nuclei, satisfies $\langle \psi, H \psi \rangle \ge -C (N + K) \|\psi\|^2$.

Sources: F. J. Dyson and A. Lenard, Stability of Matter. I, J. Math. Phys. 8 (1967), 423–434,
abstract (a lower bound proportional to the number of particles when all particles belong to a
fixed number of fermion species), https://doi.org/10.1063/1.1705209; E. H. Lieb and
W. E. Thirring, Bound for the Kinetic Energy of Fermions Which Proves the Stability of Matter,
Phys. Rev. Lett. 35 (1975), 687–689, abstract (a short proof of the stability of matter),
https://doi.org/10.1103/physrevlett.35.687; E. H. Lieb and R. Seiringer, The Stability of Matter
in Quantum Mechanics, Cambridge University Press, 2009, Chapter 7, pp. 121–138
(not read; unverified), https://doi.org/10.1017/cbo9780511819681. The abstracts read do not state
clause 2, nor how $C$ depends on $q$ and $\bar Z$. -/
public theorem_wanted dysonLenard_liebThirring_stabilityOfMatter :
    ∀ (q : ℕ) (Zbar : ℝ), 1 ≤ q → 0 < Zbar → ∃ C : ℝ,
      (∀ (N K : ℕ) (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ), 1 ≤ N → 1 ≤ K →
        (∀ k, 0 < Z k ∧ Z k ≤ Zbar) → Function.Injective R →
        ∀ φ : SpinWaveFn N q, electronicAdmissible .fermionic φ →
          -C * ((N : ℝ) + K) * waveNormSq φ ≤ energyExpectation (electronicAction Z R) φ) ∧
      (∀ (N K : ℕ) (Z M : Fin K → ℝ), 1 ≤ N → 1 ≤ K →
        (∀ k, 0 < Z k ∧ Z k ≤ Zbar) → (∀ k, 0 < M k) →
        ∀ φ : SpinWaveFn (N + K) q, IsSmoothCompactWave φ →
          IsExchangeSymmetric (Fin.append (fun _ : Fin N => (none : Option (Fin K)))
            (fun k => some k)) Option.isNone φ →
          -C * ((N : ℝ) + K) * waveNormSq φ ≤ energyExpectation (moleculeAction N K M Z) φ)

end WantedExt.Chemistry.StabilityOfMatter
