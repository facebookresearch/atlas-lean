/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian

/-! # Dyson's $N^{7/5}$ instability of bosonic matter -/

@[expose] public section

namespace WantedExt.Chemistry.StabilityOfMatter

open Domains.Chemistry.StabilityOfMatter

/-- **Dyson's $N^{7/5}$ law for charged bosons.** Units $\hbar = e = 1$, with every particle of
mass $1$, so that each has kinetic energy $-\frac12\Delta$. For $N \ge 1$, consider $2N$
spinless mobile particles at $x_1, \dots, x_{2N} \in \mathbb{R}^3$ with charges $e_i = +1$ for
$i \le N$ and $e_i = -1$ for $i > N$, and the Hamiltonian

$$H_N = \sum_{i=1}^{2N} -\tfrac12 \Delta_i + \sum_{1 \le i < j \le 2N}
  \frac{e_i e_j}{|x_i - x_j|}.$$

Let $E(N)$ be the infimum of $\langle \psi, H_N \psi \rangle$ over the smooth compactly
supported $\psi$ with $\|\psi\| = 1$ that are symmetric under the exchange of any two particles
of equal charge. Then there are real numbers $0 < c \le C$ and an integer $N_0 \ge 1$ such that,
for every $N \ge 1$, this infimum $E(N)$ is a real number with $-C N^{7/5} \le E(N)$, and
$E(N) \le -c N^{7/5}$ when moreover $N \ge N_0$.

Sources: F. J. Dyson, Ground-State Energy of a Finite System of Charged Particles, J. Math.
Phys. 8 (1967), 1538–1545, abstract (the upper bound, for $N$ positive and $N$ negative charges
without an exclusion principle), https://doi.org/10.1063/1.1705389; J. G. Conlon, E. H. Lieb and
H.-T. Yau, The $N^{7/5}$ law for charged bosons, Comm. Math. Phys. 116 (1988), 417–448, abstract
(the lower bound), https://doi.org/10.1007/bf01229202. The abstracts do not state the masses,
the units or the symmetry within each charge species. -/
public theorem_wanted dyson_bosonicMatter_instability :
    ∃ (c C : ℝ) (N₀ : ℕ), 0 < c ∧ c ≤ C ∧ 1 ≤ N₀ ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ E : ℝ, IsGroundStateEnergy
          (fun φ : SpinWaveFn (N + N) 1 => IsSmoothCompactWave φ ∧ IsExchangeSymmetric
            (Fin.append (fun _ : Fin N => true) (fun _ : Fin N => false)) (fun _ => false) φ)
          (coulombAction (fun _ => 1) (Fin.append (fun _ : Fin N => (1 : ℝ)) (fun _ => -1))
            (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → Fin 3 → ℝ) 0) E ∧
        -C * (N : ℝ) ^ ((7 : ℝ) / 5) ≤ E ∧ (N₀ ≤ N → E ≤ -c * (N : ℝ) ^ ((7 : ℝ) / 5))

end WantedExt.Chemistry.StabilityOfMatter
