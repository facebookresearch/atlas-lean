/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Domains.Chemistry.ElectronicStructure.DensityFunctional

/-! # Lieb's convex-analytic Legendre–Fenchel duality theorem for density-functional theory -/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

open Filter MeasureTheory Topology

/-- An extended-real functional $F$ is convex on $X = L^1 \cap L^3$:
$F(t\rho + (1 - t)\sigma) \le tF(\rho) + (1 - t)F(\sigma)$ for $\rho, \sigma \in X$ and
$0 < t < 1$, in the arithmetic of $[-\infty, \infty]$.

Source: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.2, first paragraph
(convexity of Lieb's functional); numbers from arXiv:1912.10424v4;
https://doi.org/10.1007/978-3-031-22340-2_3. The source does not state the definition on $L^1
\cap L^3$. -/
def IsConvexOnDensitySpace (F : (PhysicalSpace → ℝ) → EReal) : Prop :=
  ∀ ρ σ, IsDensitySpaceElement ρ → IsDensitySpaceElement σ → ∀ t : ℝ, 0 < t → t < 1 →
    F (t • ρ + (1 - t) • σ) ≤ (t : EReal) * F ρ + ((1 - t : ℝ) : EReal) * F σ

/-- An extended-real functional $F$ is weakly sequentially lower semicontinuous on
$X = L^1 \cap L^3$ for the pairing with $L^{3/2} + L^\infty$: whenever $\rho$ and all
$\rho_k$ lie in $X$ and $\int v\rho_k \to \int v\rho$ for every $v \in L^{3/2} + L^\infty$,
$F(\rho) \le \liminf_k F(\rho_k)$.

Source: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.3, Theorem 5 (weak lower
semicontinuity); numbers from arXiv:1912.10424v4; https://doi.org/10.1007/978-3-031-22340-2_3.
The source does not state the pairing with $L^{3/2} + L^\infty$. -/
def IsWeakSeqLowerSemicontinuous (F : (PhysicalSpace → ℝ) → EReal) : Prop :=
  ∀ (ρ : PhysicalSpace → ℝ) (ρs : ℕ → PhysicalSpace → ℝ), IsDensitySpaceElement ρ →
    (∀ k, IsDensitySpaceElement (ρs k)) →
    (∀ v, IsDualPotential v →
      Tendsto (fun k => ∫ x, v x * ρs k x) atTop (𝓝 (∫ x, v x * ρ x))) →
    F ρ ≤ liminf (fun k => F (ρs k)) atTop

/-- Lieb's duality theorem, part 1. Let $q \ge 1$ be the number of spin states and $N = n + 1$
the number of electrons, and let $E(v)$ be the ground-state energy in the external potential
$v$ (kinetic energy $-\frac12\Delta$, Coulomb repulsion). Then $E$ is concave on
$L^{3/2} + L^\infty$; for every $v \in L^{3/2} + L^\infty$ the energies of admissible states
in $v$ are bounded below; and $E$ is continuous at every $v \in L^{3/2} + L^\infty$ for the
norm of $L^{3/2} + L^\infty$. Here an infimum of a set of reals that is empty or not bounded
below, and an integral of a function that is not integrable, are $0$.

Source: E. H. Lieb, *Density functionals for coulomb systems*, International Journal of Quantum
Chemistry 24 (1983), 243–277, as cited in M. Lewin, E. H. Lieb and R. Seiringer, *Universal
Functionals in Density Functional Theory*, in *Density Functional Theory*, Springer (2023), 115–182,
§2.2, Theorem 3, reference [116] (not read; unverified). Concavity: M. Lewin, E. H. Lieb and R.
Seiringer, *Universal Functionals in Density Functional Theory*, in *Density Functional Theory*,
Springer (2023), 115–182, §2.2, first paragraph; numbers from arXiv:1912.10424v4;
https://doi.org/10.1007/978-3-031-22340-2_3. The lower bound: T. Helgaker and A. M. Teale, *Lieb
variation principle in density-functional theory*, in *The Physics and Mathematics of Elliott Lieb*,
Vol. I, EMS Press (2022), §1.1.5, the sentence after Eq. (1.15) ($E(v)$ is finite for each
$v \in L^{3/2} + L^\infty$); the continuity: §1.1.10, the paragraph after Eq. (1.38) (the
ground-state energy is concave and everywhere finite, hence continuous); numbers from
arXiv:2204.12216v1; https://arxiv.org/abs/2204.12216. -/
public theorem_wanted dftEnergy_concave_continuous (q n : ℕ) (hq : 1 ≤ q) :
    ConcaveOn ℝ {v | IsDualPotential v} (dftEnergy q n) ∧
    (∀ v, IsDualPotential v → BddBelow {E : ℝ | ∃ Ψ G, IsAdmissibleState q (n + 1) Ψ G ∧
      E = manyBodyEnergy v 0 Ψ G}) ∧
    ∀ v, IsDualPotential v → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ w, IsDualPotential w →
      dualPotentialNorm (w - v) < δ → |dftEnergy q n w - dftEnergy q n v| < ε

/-- Lieb's duality theorem, part 2. For $q \ge 1$ spin states and $N = n + 1$ electrons,
Lieb's functional $F_{\mathrm L}$ is convex on $X = L^1 \cap L^3$; for $\rho \in X$,
$F_{\mathrm L}(\rho)$ is a real number exactly when $\rho$ is an $N$-representable density; and
for every $v \in L^{3/2} + L^\infty$,

$$E(v) = \inf_\rho\Big(F_{\mathrm L}(\rho) + \int v\rho\Big),$$

the infimum in $[-\infty, \infty]$ over $N$-representable densities $\rho$.

Source: E. H. Lieb, *Density functionals for coulomb systems*, International Journal of Quantum
Chemistry 24 (1983), 243–277, as cited in M. Lewin, E. H. Lieb and R. Seiringer, *Universal
Functionals in Density Functional Theory*, in *Density Functional Theory*, Springer (2023),
115–182, §2.2, Theorem 3, reference [116] (not read; unverified). The formula for $E(v)$: M.
Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional Theory*, in
*Density Functional Theory*, Springer (2023), 115–182, §2.2, the display after Eq. (10); numbers
from arXiv:1912.10424v4; https://doi.org/10.1007/978-3-031-22340-2_3. Where $F_{\mathrm L}$ is
finite: M. Penz, E. I. Tellgren, M. A. Csirik, M. Ruggenthaler and A. Laestadius, *The structure
of the density-potential mapping. Part I: Standard density-functional theory*, ACS Physical
Chemistry Au 3 (2023), 334–347, §VI, the paragraph after Eq. (13) ($F_{\mathrm L}$ is infinite
outside the $N$-representable densities and finite on them, so its effective domain is the set of
$N$-representable densities), with that set defined in §III; numbers from arXiv:2211.16627v3;
https://doi.org/10.1021/acsphyschemau.2c00069. -/
public theorem_wanted liebFunctional_duality (q n : ℕ) (hq : 1 ≤ q) :
    IsConvexOnDensitySpace (liebFunctional q n) ∧
    (∀ ρ, IsDensitySpaceElement ρ →
      ((∃ a : ℝ, liebFunctional q n ρ = a) ↔ IsNRepresentableDensity n ρ)) ∧
    ∀ v, IsDualPotential v →
      ((dftEnergy q n v : ℝ) : EReal) =
        ⨅ (ρ : PhysicalSpace → ℝ) (_ : IsNRepresentableDensity n ρ),
          liebFunctional q n ρ + ((∫ x, v x * ρ x : ℝ) : EReal)

/-- Lieb's duality theorem, part 3. For $q \ge 1$ spin states and $N = n + 1$ electrons:

1. for every $N$-representable density $\rho$, $F_{\mathrm L}(\rho)$ is the smallest value of
   $\sum_j p_j\langle\Psi_j, H_0\Psi_j\rangle$ over mixed states
   $\sum_j p_j|\Psi_j\rangle\langle\Psi_j|$ whose density $\sum_j p_j\rho_{\Psi_j}$ equals
   $\rho$ almost everywhere, and the smallest value is attained;
2. $F_{\mathrm L} \le F_{\mathrm{LL}}$ on $X = L^1 \cap L^3$;
3. every functional that is convex and weakly sequentially lower semicontinuous on $X$ and
   lies below $F_{\mathrm{LL}}$ on $X$ lies below $F_{\mathrm L}$ on $X$.

Here $H_0$ is the Hamiltonian without external potential, and a series that does not converge
sums to $0$.

Source: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.2, Eq. (9), Theorem 2 and
Eq. (10), and the sentence before Eq. (9) (the convex hull of the Levy–Lieb functional); numbers
from arXiv:1912.10424v4; https://doi.org/10.1007/978-3-031-22340-2_3. E. H. Lieb, *Density
functionals for coulomb systems*, International Journal of Quantum Chemistry 24 (1983), 243–277,
as cited in M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.2, Theorem 3, reference
[116] (not read; unverified). -/
public theorem_wanted liebFunctional_eq_min_density_matrix (q n : ℕ) (hq : 1 ≤ q) :
    (∀ ρ, IsNRepresentableDensity n ρ →
      (∃ p Ψ G, IsMixedState q n p Ψ G ∧
        (fun x => ∑' j, p j * stateDensity (Ψ j) x) =ᵐ[volume] ρ ∧
        liebFunctional q n ρ = ((∑' j, p j * manyBodyEnergy 0 0 (Ψ j) (G j) : ℝ) : EReal)) ∧
      ∀ p Ψ G, IsMixedState q n p Ψ G →
        (fun x => ∑' j, p j * stateDensity (Ψ j) x) =ᵐ[volume] ρ →
        liebFunctional q n ρ ≤ ((∑' j, p j * manyBodyEnergy 0 0 (Ψ j) (G j) : ℝ) : EReal)) ∧
    (∀ ρ, IsDensitySpaceElement ρ → liebFunctional q n ρ ≤ levyLiebFunctional q n ρ) ∧
    ∀ F : (PhysicalSpace → ℝ) → EReal, IsConvexOnDensitySpace F → IsWeakSeqLowerSemicontinuous F →
      (∀ ρ, IsDensitySpaceElement ρ → F ρ ≤ levyLiebFunctional q n ρ) →
      ∀ ρ, IsDensitySpaceElement ρ → F ρ ≤ liebFunctional q n ρ

end WantedExt.Chemistry.ElectronicStructure
