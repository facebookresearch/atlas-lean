/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.ElectronicStructure.HartreeFock

/-! # Lieb's variational principle for Hartree–Fock theory -/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

/-- Lieb's variational principle. Let $q \ge 1$ be the number of spin states, $N \ge 1$, and let
$K \ge 1$ nuclei have charges $Z_k > 0$ at distinct positions $R_k$. Then:

1. the Hartree–Fock energy $E^{\mathrm{HF}}(N)$ equals the infimum of the Hartree–Fock
   functional over admissible one-particle density matrices
   $\gamma = \sum_j w_j|f_j\rangle\langle f_j|$ of trace $N$, $0 \le \gamma \le 1$;
2. the clamped-nuclei ground-state energy $E^{\mathrm Q}_N$ is at most $E^{\mathrm{HF}}(N)$.

Here an infimum of a set of reals that is empty or not bounded below, an integral of a function
that is not integrable, the sum of a series that does not converge, and a quotient by $0$ are
$0$.

Source: E. H. Lieb, *Variational Principle for Many-Fermion Systems*, Physical Review Letters 46
(1981), 457–459, abstract (for a positive two-body interaction the ground-state energy is at
most the Hartree–Fock energy, which is at most the energy of any one-body density matrix);
https://doi.org/10.1103/physrevlett.46.457. Part 1 for molecules, two spin values and
$N \ge 2$: V. Bach, *Hartree–Fock Theory, Lieb's Variational Principle, and their
Generalizations*, in *The Physics and Mathematics of Elliott Lieb*, Vol. I, EMS Press (2022),
§III, Theorem 3, with the Hamiltonian of §I, Eq. (I.2); numbers from arXiv:2209.10189v1;
https://arxiv.org/abs/2209.10189. Part 1 for one nucleus and two spin values: J. P. Solovej,
*The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics 158 (2003), 509–576,
§3, Theorem 3.10; https://doi.org/10.4007/annals.2003.158.509. -/
public theorem_wanted lieb_variational_principle (q : ℕ) (hq : 1 ≤ q) (N : ℕ) (hN : 1 ≤ N)
    (K : ℕ) (hK : 1 ≤ K) (Z : Fin K → ℝ) (hZ : ∀ k, 0 < Z k) (R : Fin K → PhysicalSpace)
    (hR : Function.Injective R) :
    hartreeFockEnergy q N Z R = extendedHartreeFockEnergy q N Z R ∧
    clampedNucleiEnergy q N Z R ≤ hartreeFockEnergy q N Z R

end WantedExt.Chemistry.ElectronicStructure
