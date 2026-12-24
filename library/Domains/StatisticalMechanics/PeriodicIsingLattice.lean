/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Periodic Ising lattices with a prescribed edge

Spins in `{0, 1}` sit at the sites of the half-plane `ℤ × ℕ`. Copies of one `K × K` Ising block,
with integer nearest-neighbour couplings and integer fields, tile the half-plane so that adjacent
copies share a row or a column, and the spins of the edge row `ℤ × {0}` are fixed to an eventually
periodic configuration. A ground state is a configuration agreeing with the edge whose energy no
change at finitely many sites lowers, the energy change being summed over the copies of the block
that contain a changed site; the magnetization is the density of `1`-spins over the boxes
`[-n, n] × [0, n]`.
-/

@[expose] public section

open Filter Topology

namespace Domains.StatisticalMechanics.PeriodicIsingLattice

variable {K : ℕ}

-- Two sites of the `K × K` block are adjacent when they differ by one in exactly one coordinate.
@[nolint docBlame]
def BlockAdjacent (x y : Fin K × Fin K) : Prop :=
  (x.1 = y.1 ∧ ((x.2 : ℕ) + 1 = y.2 ∨ (y.2 : ℕ) + 1 = x.2)) ∨
    (x.2 = y.2 ∧ ((x.1 : ℕ) + 1 = y.1 ∨ (y.1 : ℕ) + 1 = x.1))

-- The block Hamiltonian `∑ c x y σ x σ y + ∑ M x σ x` of a block configuration `σ`, the first sum
-- over ordered pairs of sites, with the spins `0` and `1` read as the integers `0` and `1`.
@[nolint docBlame]
def blockEnergy (c : Fin K × Fin K → Fin K × Fin K → ℤ) (M : Fin K × Fin K → ℤ)
    (σ : Fin K × Fin K → Fin 2) : ℤ :=
  (∑ x, ∑ y, c x y * (σ x : ℤ) * (σ y : ℤ)) + ∑ x, M x * (σ x : ℤ)

-- The site of the half-plane at which the copy `q = (i, j)` puts the block site `a = (a₁, a₂)`:
-- `((K - 1) i + a₁, (K - 1) j + a₂)`.
@[nolint docBlame]
def copySite (K : ℕ) (q : ℤ × ℕ) (a : Fin K × Fin K) : ℤ × ℕ :=
  (((K - 1 : ℕ) : ℤ) * q.1 + (a.1 : ℕ), (K - 1) * q.2 + a.2)

-- The energy of the copy `q` in the configuration `s`: the block Hamiltonian of `s` restricted to
-- the copy.
@[nolint docBlame]
def copyEnergy (c : Fin K × Fin K → Fin K × Fin K → ℤ) (M : Fin K × Fin K → ℤ)
    (s : ℤ × ℕ → Fin 2) (q : ℤ × ℕ) : ℤ :=
  blockEnergy c M fun a => s (copySite K q a)

-- The configuration `s` agrees with the edge configuration `e` on the edge row `ℤ × {0}`.
@[nolint docBlame]
def AgreesWithEdge (e : ℤ → Fin 2) (s : ℤ × ℕ → Fin 2) : Prop :=
  ∀ n : ℤ, s (n, 0) = e n

-- The edge configuration repeats a word of length `p ≥ 1` to the right of some `N` and to the
-- left of `-N`.
@[nolint docBlame]
def EventuallyPeriodic (e : ℤ → Fin 2) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∃ N : ℤ, ∀ n : ℤ, N ≤ n → e (n + p) = e n ∧ e (-n - p) = e (-n)

-- `s` agrees with `e`, and for every configuration `s'` agreeing with `e` and differing from `s`
-- at finitely many sites, the energy change summed over the copies of the block is at least `0`.
@[nolint docBlame]
def IsGroundState (c : Fin K × Fin K → Fin K × Fin K → ℤ) (M : Fin K × Fin K → ℤ)
    (e : ℤ → Fin 2) (s : ℤ × ℕ → Fin 2) : Prop :=
  AgreesWithEdge e s ∧ ∀ s' : ℤ × ℕ → Fin 2, AgreesWithEdge e s' → {x | s' x ≠ s x}.Finite →
    0 ≤ ∑ᶠ q : ℤ × ℕ, (copyEnergy c M s' q - copyEnergy c M s q)

-- The number of `1`-spins of `s` in the box `[-n, n] × [0, n]`.
@[nolint docBlame]
def onesInBox (s : ℤ × ℕ → Fin 2) (n : ℕ) : ℕ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.range (n + 1)).filter fun x => s x = 1).card

-- The density of `1`-spins of `s` over the boxes `[-n, n] × [0, n]` tends to `m`.
@[nolint docBlame]
def HasMagnetization (s : ℤ × ℕ → Fin 2) (m : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (onesInBox s n : ℝ) / ((2 * n + 1) * (n + 1))) atTop (𝓝 m)

/-- A periodic Ising lattice with a prescribed edge, and a ground state of it with magnetization
$m$. Spins $s_{\mathbf x} \in \{0, 1\}$ sit at the sites $\mathbf x$ of the half-plane
$\mathbb Z \times \mathbb N$, whose row $\mathbb Z \times \{0\}$ is the edge. The lattice is given
by a block size $K \geq 2$; integer couplings $c_{\mathbf x, \mathbf y}$ and integer fields
$M_{\mathbf x}$ on the sites of the $K \times K$ block $\{0, \dots, K-1\}^2$, with
$c_{\mathbf x, \mathbf y} = 0$ unless $|\mathbf x - \mathbf y|_1 = 1$; and an edge configuration
$e \in \{0, 1\}^{\mathbb Z}$ that is eventually periodic on both sides: for some $p \geq 1$ and
$N \in \mathbb Z$, $e(n + p) = e(n)$ and $e(-n - p) = e(-n)$ for every $n \geq N$. The block
Hamiltonian of a configuration $\sigma$ of the block is

$$H_K(\sigma) = \sum_{\mathbf x, \mathbf y} c_{\mathbf x, \mathbf y}\, \sigma_{\mathbf x}
\sigma_{\mathbf y} + \sum_{\mathbf x} M_{\mathbf x}\, \sigma_{\mathbf x},$$

the first sum over ordered pairs of block sites. For $(i, j) \in \mathbb Z \times \mathbb N$, the
copy $C_{i,j}$ of the block puts the block site $(a_1, a_2)$ at the site
$((K-1)i + a_1, (K-1)j + a_2)$, so that adjacent copies share a row or a column; $s|_C$ is the
configuration $s$ read on the copy $C$.

A configuration $s$ is a ground state if $s(n, 0) = e(n)$ for every $n \in \mathbb Z$ and, for
every configuration $s'$ with $s'(n, 0) = e(n)$ for every $n$ that differs from $s$ at finitely
many sites,

$$\sum_{C} \bigl(H_K(s'|_C) - H_K(s|_C)\bigr) \geq 0,$$

the sum over the copies $C$ that contain a changed site, which are finitely many (every other copy
contributes $0$). The configuration $s$ has magnetization $m$ if

$$\lim_{n \to \infty} \frac{\#\{\mathbf x \in [-n, n] \times [0, n] : s_{\mathbf x} = 1\}}
{(2n+1)(n+1)} = m.$$

The predicate holds exactly when $K \geq 2$, the couplings vanish off adjacent pairs, $e$ is
eventually periodic on both sides, $s$ is a ground state and $s$ has magnetization $m$; it fails
for data that break one of the first three conditions.

Source claims: Gu, Weedbrook, Perales and Nielsen encode the run of a cellular automaton in the
ground states of periodic Ising lattices, the edge holding the initial condition, with Ising blocks
whose ground states implement the update rule, a three-way fan-out and a swap (arXiv:0809.0151,
Section IV and Appendix A). Replacing the fan-out blocks by large "magnifier" blocks, whose ground
states are all $0$ or all $1$ according to their input, they conclude that the magnetization of the
ground state is undecidable (Section V, item 1), argue in the same way for finite-range
correlations and the zero-temperature degeneracy (items 3 and 4), and argue for the correlation
length by a reduction from whether the encoded automaton eventually has no live cells (item 2).
The prosperity argument behind this is given for the two-dimensional Game of Life and Life without
Death (Section V).

Source claims: The review of Perales-Eceiza, Cubitt, Gu, Pérez-García and Wolf presents the
undecidability of the ground-state magnetization, degeneracy and correlation length of such
lattices as established (arXiv:2410.16532v2, Section 5.1.1, p. 32).

Source claims: For finite lattices, Gu and Perales give a proof that the ground-state decision
problem for square Ising Hamiltonians is NP-complete: given the Hamiltonian and a threshold, does
some configuration have energy at most the threshold (arXiv:1204.1084v2, Sections I and V, after
Barahona).

Sources:
- [M. Gu, C. Weedbrook, Á. Perales and M. A. Nielsen, *More really is different*, Physica D 238
  (2009) 835–839 (not read; unverified)][gu2009morereally].
- [M. Gu, C. Weedbrook, Á. Perales and M. A. Nielsen, *More Really is Different*, arXiv:0809.0151
  (Section II, eq. (1) and Fig. 1)][gu2008morereallyarxiv], for spins in $\{0, 1\}$, the
  Hamiltonian $\sum c_{\mathbf x, \mathbf y} s_{\mathbf x} s_{\mathbf y} + \sum M_{\mathbf x}
  s_{\mathbf x}$ with only adjacent spins interacting, the tessellation by copies of a $K \times K$
  block in which adjacent copies share a row or a column, a one-dimensional edge whose spins an
  external field fixes, ground states as the configurations minimizing the energy, and the
  magnetization as the proportion of $1$-spins; the half-plane, the block size $K \geq 2$, the
  integer coefficients, the eventually periodic edge, ground states through finite changes, the box
  density and the sum over ordered pairs are this definition's conventions.
- [M. Gu and Á. Perales, *Encoding universal computation in the ground states of Ising lattices*,
  Physical Review E 86 (2012) 011116 (not read; unverified)][gu2012encodingising].
- [M. Gu and Á. Perales, *Encoding Universal Computation in the Ground States of Ising Lattices*,
  arXiv:1204.1084v2 (Sections I and V)][gu2012encodingisingarxiv], for the finite-lattice remark.
- [Á. Perales-Eceiza, T. Cubitt, M. Gu, D. Pérez-García and M. M. Wolf, *Undecidability in
  physics: a review*, Physics Reports 1138 (2025) 1–29
  (not read; unverified)][peraleseceiza2025undecidability].
- [Á. Perales-Eceiza, T. Cubitt, M. Gu, D. Pérez-García and M. M. Wolf, *Undecidability in
  Physics: a Review*, arXiv:2410.16532v2 (Section 5.1.1,
  p. 32)][peraleseceiza2025undecidabilityarxiv]. -/
def IsGroundStateWithMagnetization (K : ℕ) (c : Fin K × Fin K → Fin K × Fin K → ℤ)
    (M : Fin K × Fin K → ℤ) (e : ℤ → Fin 2) (s : ℤ × ℕ → Fin 2) (m : ℝ) : Prop :=
  2 ≤ K ∧ (∀ x y, ¬ BlockAdjacent x y → c x y = 0) ∧ EventuallyPeriodic e ∧
    IsGroundState c M e s ∧ HasMagnetization s m

end Domains.StatisticalMechanics.PeriodicIsingLattice
