/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Domains.Chemistry.ElectronicStructure.CoulombSystems

/-!
# Universal density functionals, fractional occupations and ensembles

Three constructions of density-functional theory for $N = n + 1$ electrons with $q$ spin
states in Hartree atomic units: the ground-state energy as a function of the external
potential, with Lieb's functional and the Levy–Lieb functional; the energy of fractionally
occupied orbitals in a finite orbital basis; and the energy of number-conserving ensembles of
clamped-nuclei states with a fractional mean electron number.

## Conventions

The electron number is written $n + 1$, so it is at least $1$. The integral of a function that
is not integrable is $0$, the infimum of a set of reals that is empty or not bounded below is
$0$, the sum of a series that does not converge is $0$, and $L^\infty$ norms and $L^{3/2}$ norms
are read as real numbers. Extended-real suprema and infima are those of $[-\infty, \infty]$.

## References

* M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional Theory*,
  in *Density Functional Theory*, Springer (2023), 115–182, §2.1–2.3; numbers from
  arXiv:1912.10424v4.
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.ElectronicStructure

open MeasureTheory

/-- A real function $v$ on $\mathbb R^3$ lies in $L^{3/2}(\mathbb R^3) + L^\infty(\mathbb R^3)$:
$v = v_1 + v_2$ with $v_1 \in L^{3/2}$ and $v_2 \in L^\infty$.

Source: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.2, Theorem 3 with
$d = 3$; numbers from arXiv:1912.10424v4; https://doi.org/10.1007/978-3-031-22340-2_3. -/
def IsDualPotential (v : PhysicalSpace → ℝ) : Prop :=
  ∃ v₁ v₂ : PhysicalSpace → ℝ, MemLp v₁ (3 / 2) ∧ MemLp v₂ ⊤ ∧ v = v₁ + v₂

/-- The norm $\inf\{\|v_1\|_{3/2} + \|v_2\|_\infty : v = v_1 + v_2\}$ of
$L^{3/2} + L^\infty$, the infimum taken over decompositions with $v_1 \in L^{3/2}$ and
$v_2 \in L^\infty$; it is $0$ when there is none.

Source: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.2, Theorem 3 with $d = 3$,
which takes the potentials in $L^{3/2} + L^\infty$; numbers from arXiv:1912.10424v4;
https://doi.org/10.1007/978-3-031-22340-2_3. The source does not state the norm of that space. -/
def dualPotentialNorm (v : PhysicalSpace → ℝ) : ℝ :=
  sInf {a : ℝ | ∃ v₁ v₂ : PhysicalSpace → ℝ, MemLp v₁ (3 / 2) ∧ MemLp v₂ ⊤ ∧ v = v₁ + v₂ ∧
    a = (eLpNorm v₁ (3 / 2) volume).toReal + (eLpNorm v₂ ⊤ volume).toReal}

/-- A real function $\rho$ on $\mathbb R^3$ lies in $L^1(\mathbb R^3) \cap L^3(\mathbb R^3)$.

Source: E. H. Lieb, *Density functionals for coulomb systems*, International Journal of Quantum
Chemistry 24 (1983), 243–277, as cited in M. Lewin, E. H. Lieb and R. Seiringer, *Universal
Functionals in Density Functional Theory*, in *Density Functional Theory*, Springer (2023),
115–182, §2.2, Theorem 3, reference [116] (not read; unverified). -/
def IsDensitySpaceElement (ρ : PhysicalSpace → ℝ) : Prop :=
  MemLp ρ 1 ∧ MemLp ρ 3

/-- The ground-state energy $E(v)$ of $N = n + 1$ electrons with $q$ spin states, kinetic
energy $-\frac12\Delta$ and Coulomb repulsion in the external potential $v$, with no constant
added.

Source: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.1, Eq. (2) and the
definition of the ground-state energy after Eq. (3), with $d = 3$ and the pair potential
$1/|r|$; numbers from arXiv:1912.10424v4; https://doi.org/10.1007/978-3-031-22340-2_3. -/
def dftEnergy (q n : ℕ) (v : PhysicalSpace → ℝ) : ℝ :=
  manyBodyGroundStateEnergy q (n + 1) v 0

/-- Lieb's functional $F_{\mathrm L}(\rho) = \sup_v \big(E(v) - \int v\rho\big)$, the supremum
in $[-\infty, \infty]$ over $v \in L^{3/2} + L^\infty$.

Source: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.2, Theorem 3, Eq. (11),
first line, with $d = 3$; numbers from arXiv:1912.10424v4;
https://doi.org/10.1007/978-3-031-22340-2_3. -/
def liebFunctional (q n : ℕ) (ρ : PhysicalSpace → ℝ) : EReal :=
  ⨆ v : {v : PhysicalSpace → ℝ // IsDualPotential v},
    ((dftEnergy q n v.val - ∫ x, v.val x * ρ x : ℝ) : EReal)

/-- A real function $\rho$ on $\mathbb R^3$ is an $N$-representable density, $N = n + 1$:
$\rho \ge 0$ almost everywhere, $\sqrt\rho$, viewed as a complex function, has weak derivatives in
$L^2$ along the coordinate directions, and $\int\rho = N$.

Source: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.1, Theorem 1 and
Eq. (6), with $d = 3$; numbers from arXiv:1912.10424v4;
https://doi.org/10.1007/978-3-031-22340-2_3. -/
def IsNRepresentableDensity (n : ℕ) (ρ : PhysicalSpace → ℝ) : Prop :=
  (∀ᵐ x, 0 ≤ ρ x) ∧
    (∃ g, HasWeakL2Derivatives coordinateDirection (fun x => (Real.sqrt (ρ x) : ℂ)) g) ∧
    ∫ x, ρ x = (n + 1 : ℕ)

/-- The one-body density
$\rho_\Psi(y) = N\sum_s\int|\Psi(s; y, r_1, \dots, r_n)|^2\,dr_1\cdots dr_n$ of a wavefunction
of $N = n + 1$ electrons, with the first position set to $y$.

Source: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.1, the density in
Eq. (3) and Theorem 1; numbers from arXiv:1912.10424v4;
https://doi.org/10.1007/978-3-031-22340-2_3. -/
def stateDensity {q n : ℕ} (Ψ : (Fin (n + 1) → Fin q) → (Fin (n + 1) → PhysicalSpace) → ℂ)
    (y : PhysicalSpace) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * ∑ s, ∫ r : Fin n → PhysicalSpace,
    ‖Ψ s (Fin.cons y r : Fin (n + 1) → PhysicalSpace)‖ ^ 2

/-- The triple $(p, \Psi, G)$ gives a mixed state $\Gamma = \sum_j p_j|\Psi_j\rangle\langle\Psi_j|$
of $N = n + 1$ electrons: $p_j \ge 0$, the series $\sum_j p_j$ converges to $1$, every
$(\Psi_j, G_j)$ is an admissible state, and the series
$\sum_j p_j\langle\Psi_j, H_0\Psi_j\rangle$ of energies without external potential converges.

Source: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.2, the paragraph after
Eq. (9); numbers from arXiv:1912.10424v4; https://doi.org/10.1007/978-3-031-22340-2_3. -/
def IsMixedState (q n : ℕ) (p : ℕ → ℝ)
    (Ψ : ℕ → (Fin (n + 1) → Fin q) → (Fin (n + 1) → PhysicalSpace) → ℂ)
    (G : ℕ → (Fin (n + 1) → Fin q) → (Fin (n + 1) × Fin 3) → (Fin (n + 1) → PhysicalSpace) → ℂ) :
    Prop :=
  (∀ j, 0 ≤ p j) ∧ HasSum p 1 ∧ (∀ j, IsAdmissibleState q (n + 1) (Ψ j) (G j)) ∧
    Summable (fun j => p j * manyBodyEnergy 0 0 (Ψ j) (G j))

/-- The Levy–Lieb functional $F_{\mathrm{LL}}(\rho)$: the infimum in $[-\infty, \infty]$ of the
energy $\langle\Psi, H_0\Psi\rangle$ without external potential over admissible states of
$N = n + 1$ electrons whose density equals $\rho$ almost everywhere; it is $\infty$ when there
is none.

Source: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.1, Eq. (8); numbers from
arXiv:1912.10424v4; https://doi.org/10.1007/978-3-031-22340-2_3. -/
def levyLiebFunctional (q n : ℕ) (ρ : PhysicalSpace → ℝ) : EReal :=
  ⨅ (Ψ : (Fin (n + 1) → Fin q) → (Fin (n + 1) → PhysicalSpace) → ℂ)
    (G : (Fin (n + 1) → Fin q) → (Fin (n + 1) × Fin 3) → (Fin (n + 1) → PhysicalSpace) → ℂ)
    (_ : IsAdmissibleState q (n + 1) Ψ G ∧ stateDensity Ψ =ᵐ[volume] ρ),
    ((manyBodyEnergy 0 0 Ψ G : ℝ) : EReal)

/-- The density matrix $\gamma = \sum_i n_i|\varphi_i\rangle\langle\varphi_i|$ on
$\mathbb C^d$ of $M$ vectors $\varphi_i \in \mathbb C^d$ with real occupations $n_i$.

Source: J. F. Janak, *Proof that $\partial E/\partial n_i = \varepsilon_i$ in density-functional
theory*, Physical Review B 18 (1978), 7165–7168, abstract (orbital occupations);
https://doi.org/10.1103/physrevb.18.7165; M. Lewin, E. H. Lieb and R. Seiringer, *Universal
Functionals in Density Functional Theory*, in *Density Functional Theory*, Springer (2023),
115–182, §2.1, the paragraph after Eq. (22) (the Kohn–Sham method with fractional occupations);
numbers from arXiv:1912.10424v4; https://doi.org/10.1007/978-3-031-22340-2_3. The sources do not
state the finite-dimensional form. -/
def occupationDensityMatrix {M d : ℕ} (n : Fin M → ℝ) (φ : Fin M → Fin d → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ i, (n i : ℂ) • Matrix.vecMulVec (φ i) (star (φ i))

/-- The energy $E(n, \varphi) = \sum_i n_i\,\mathrm{Re}\langle\varphi_i, h\varphi_i\rangle +
G(\gamma)$ of $M$ orbitals $\varphi_i \in \mathbb C^d$ with occupations $n_i$, where $h$ is a
$d \times d$ matrix, $G$ is a real function on the complex $d \times d$ matrices and
$\gamma = \sum_i n_i|\varphi_i\rangle\langle\varphi_i|$.

Source: J. F. Janak, *Proof that $\partial E/\partial n_i = \varepsilon_i$ in density-functional
theory*, Physical Review B 18 (1978), 7165–7168, abstract (the total energy as a function of an
orbital occupation); https://doi.org/10.1103/physrevb.18.7165. The source does not state the
finite-dimensional form. -/
def janakEnergy {M d : ℕ} (h : Matrix (Fin d) (Fin d) ℂ) (G : (Fin d → Fin d → ℂ) → ℝ)
    (n : Fin M → ℝ) (φ : Fin M → Fin d → ℂ) : ℝ :=
  ∑ i, n i * (dotProduct (star (φ i)) (h.mulVec (φ i))).re +
    G (Matrix.of.symm (occupationDensityMatrix n φ))

/-- The lower convex envelope of a real sequence $(E_n)_{n \ge 0}$ at a real number $M$:
the infimum of $\sum_n p_nE_n$ over sequences $p_n \ge 0$ for which the series $\sum_n p_n$,
$\sum_n np_n$ and $\sum_n p_nE_n$ converge, to $1$, to $M$, and to the value taken.

Source: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.2, first paragraph (the
lower convex envelope of a functional), and §2.3, Eq. (17), second equality (the infimum of
$\sum_n\alpha_nE_n$ over $\alpha_n \ge 0$ with $\sum_n\alpha_n = 1$ and
$\sum_n n\alpha_n = \lambda$); numbers from arXiv:1912.10424v4;
https://doi.org/10.1007/978-3-031-22340-2_3. -/
def lowerConvexEnvelope (E : ℕ → ℝ) (M : ℝ) : ℝ :=
  sInf {S : ℝ | ∃ p : ℕ → ℝ, (∀ n : ℕ, 0 ≤ p n) ∧ HasSum p 1 ∧
    HasSum (fun n : ℕ => (n : ℝ) * p n) M ∧ Summable (fun n : ℕ => p n * E n) ∧
    S = ∑' n : ℕ, p n * E n}

/-- The triple $(w, \Psi, G)$ gives a number-conserving ensemble with mean electron number
$M$ for nuclei with charges $Z_k$ at positions $R_k$ and $q$ spin states: weights
$w(n, j) \ge 0$ whose double series converges to $1$, with $\sum_{n, j} n\,w(n, j)$ converging
to $M$, admissible $n$-electron states $(\Psi(n, j), G(n, j))$, and a convergent series
$\sum_{n, j} w(n, j)\langle\Psi(n, j), H_n\Psi(n, j)\rangle$ for the clamped-nuclei energies,
nuclear repulsion included.

Source: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.3, the grand-canonical
states before Eq. (12); numbers from arXiv:1912.10424v4;
https://doi.org/10.1007/978-3-031-22340-2_3. -/
def IsFockEnsemble (q : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) (M : ℝ)
    (w : ℕ → ℕ → ℝ) (Ψ : (n : ℕ) → ℕ → (Fin n → Fin q) → (Fin n → PhysicalSpace) → ℂ)
    (G : (n : ℕ) → ℕ → (Fin n → Fin q) → (Fin n × Fin 3) → (Fin n → PhysicalSpace) → ℂ) : Prop :=
  (∀ n j, 0 ≤ w n j) ∧ HasSum (fun p : ℕ × ℕ => w p.1 p.2) 1 ∧
    HasSum (fun p : ℕ × ℕ => (p.1 : ℝ) * w p.1 p.2) M ∧
    (∀ n j, IsAdmissibleState q n (Ψ n j) (G n j)) ∧
    Summable (fun p : ℕ × ℕ => w p.1 p.2 *
      manyBodyEnergy (fun x => -nuclearPotential Z R x) (nuclearRepulsion Z R)
        (Ψ p.1 p.2) (G p.1 p.2))

/-- The ensemble ground-state energy $\mathcal E(M)$: the infimum of
$\sum_{n, j} w(n, j)\langle\Psi(n, j), H_n\Psi(n, j)\rangle$ over number-conserving ensembles
with mean electron number $M$.

Source: J. P. Perdew, R. G. Parr, M. Levy and J. L. Balduz, *Density-Functional Theory for
Fractional Particle Number: Derivative Discontinuities of the Energy*, Physical Review Letters
49 (1982), 1691–1694, abstract (the lowest average energy of a statistical mixture with
fractional electron number); https://doi.org/10.1103/physrevlett.49.1691. -/
def ensembleEnergy (q : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) (M : ℝ) : ℝ :=
  sInf {E : ℝ | ∃ w Ψ G, IsFockEnsemble q Z R M w Ψ G ∧
    E = ∑' p : ℕ × ℕ, w p.1 p.2 *
      manyBodyEnergy (fun x => -nuclearPotential Z R x) (nuclearRepulsion Z R)
        (Ψ p.1 p.2) (G p.1 p.2)}

end Domains.Chemistry.ElectronicStructure
