/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.MolecularDynamics.MatrixHartreeFock
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# Cancès–Le Bris convergence theorem for the Roothaan iteration

For discretized Hartree–Fock theory, the Roothaan iteration decreases a two-state energy, so
that $D_{k+2} - D_k \to 0$, and each limit point of the pairs $(D_{2k}, D_{2k+1})$ is either an
aufbau solution or a pair of states between which the iteration oscillates.

## Conventions

* An orthonormal real basis of $N_b$ spin orbitals is fixed, so density matrices are real
  symmetric $N_b \times N_b$ matrices; $\|A\|^2 = \operatorname{tr}(A^{\mathsf T} A)$ is the
  square of the Frobenius (Hilbert–Schmidt) norm.
* $\mathcal P_N$ is the set of real symmetric matrices $D$ with $D^2 = D$ and
  $\operatorname{tr} D = N$; $F(D) = h + G(D)$ and
  $\mathcal E(D, D') = \operatorname{tr}(hD) + \operatorname{tr}(hD') + \operatorname{tr}(G(D)D')$.
* For $\gamma > 0$, a matrix $P \in \mathcal P_N$ is the aufbau projector of a symmetric $F$ with
  gap at least $\gamma$ exactly when the ordered eigenvalues of $F$ satisfy
  $\varepsilon_{N+1} - \varepsilon_N \ge \gamma$ and $P$ is the orthogonal projector onto the
  eigenvectors of $\varepsilon_1, \dots, \varepsilon_N$. The iteration and the uniform gap of
  the source are both encoded this way.
* A limit point of a sequence is a cluster point of it.

## References

* E. Cancès and C. Le Bris, *On the convergence of SCF algorithms for the Hartree-Fock
  equations*, ESAIM: Mathematical Modelling and Numerical Analysis 34 (2000), 749–774,
  https://doi.org/10.1051/m2an:2000102: §2.2 (p. 755, the remark that the results apply within
  a finite basis, and pp. 756–757, the Roothaan algorithm and uniform well-posedness), §3,
  Theorem 7 and Eq. (10) (pp. 760–761), the discussion after Theorem 7 and Remark 8 (p. 761),
  and the proof of Theorem 7 (pp. 765–766).
-/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.MolecularDynamics

open Domains.Chemistry.MolecularDynamics

open Filter Topology Matrix

variable {Nb : ℕ}

/-- A matrix $P$ is the aufbau projector of a matrix $F$ for $N$ electrons with gap at least
$\gamma$: $P \in \mathcal P_N$, $P$ commutes with $F$, and for some level $\mu$ every vector $v$
satisfies $v^{\mathsf T} F v \le \mu\, v^{\mathsf T} v$ when $Pv = v$ and
$v^{\mathsf T} F v \ge (\mu + \gamma)\, v^{\mathsf T} v$ when $Pv = 0$.

Source: E. Cancès and C. Le Bris, *On the convergence of SCF algorithms for the Hartree-Fock
equations*, ESAIM: Mathematical Modelling and Numerical Analysis 34 (2000), 749–774, §2.2,
pp. 756–757, the aufbau principle and condition 2 of uniform well-posedness, and Remark 8
(p. 761), the uniform gap between the eigenvalues $N$ and $N + 1$ in finite dimension;
https://doi.org/10.1051/m2an:2000102. -/
def IsAufbauProjector (N : ℕ) (F P : Matrix (Fin Nb) (Fin Nb) ℝ) (γ : ℝ) : Prop :=
  P ∈ densityProjectors Nb N ∧ F * P = P * F ∧ ∃ μ : ℝ, ∀ v : Fin Nb → ℝ,
    (P *ᵥ v = v → v ⬝ᵥ (F *ᵥ v) ≤ μ * (v ⬝ᵥ v)) ∧
    (P *ᵥ v = 0 → (μ + γ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (F *ᵥ v))

/-- A matrix $D$ is an aufbau solution of the Hartree–Fock equations: for some $\gamma > 0$, $D$
is the aufbau projector of its own Fock matrix $F(D) = h + G(D)$ with gap at least $\gamma$.

Source: E. Cancès and C. Le Bris, *On the convergence of SCF algorithms for the Hartree-Fock
equations*, ESAIM: Mathematical Modelling and Numerical Analysis 34 (2000), 749–774, §2.2,
p. 757, the critical points of the Hartree–Fock energy that satisfy the aufbau principle;
https://doi.org/10.1051/m2an:2000102. -/
def IsAufbauSolution (N : ℕ) (h : Matrix (Fin Nb) (Fin Nb) ℝ)
    (G : Matrix (Fin Nb) (Fin Nb) ℝ →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℝ)
    (D : Matrix (Fin Nb) (Fin Nb) ℝ) : Prop :=
  ∃ γ > 0, IsAufbauProjector N (fockMatrix h G D) D γ

/-- **Cancès–Le Bris theorem for the Roothaan iteration.** Let $1 \le N < N_b$, let $h$ be a
real symmetric $N_b \times N_b$ matrix, and let $G$ be a real-linear map of matrices that maps
symmetric matrices to symmetric matrices and satisfies
$\operatorname{tr}(G(D) D') = \operatorname{tr}(G(D') D)$ for symmetric $D, D'$. Let
$D_0 \in \mathcal P_N$, let $\gamma > 0$, and let each $D_{k+1}$ be the aufbau projector of
$F(D_k) = h + G(D_k)$ with gap at least $\gamma$. Then

* $\mathcal E(D_{k+1}, D_{k+2}) \le \mathcal E(D_k, D_{k+1})$ for every $k$, and the sequence
  $\mathcal E(D_k, D_{k+1})$ converges;
* $\sum_k \|D_{k+2} - D_k\|^2 < \infty$ and $\|D_{k+2} - D_k\|^2 \to 0$;
* for every limit point $(\bar D, \bar D')$ of $(D_{2k}, D_{2k+1})$, $\bar D'$ is the aufbau
  projector of $F(\bar D)$ and $\bar D$ that of $F(\bar D')$, both with gap at least $\gamma$,
  and if $\bar D = \bar D'$ then $\bar D$ is an aufbau solution.

Source: E. Cancès and C. Le Bris, *On the convergence of SCF algorithms for the Hartree-Fock
equations*, ESAIM: Mathematical Modelling and Numerical Analysis 34 (2000), 749–774, §3,
Theorem 7 (p. 760) and Eq. (10) (p. 761), with Remark 8 (p. 761) for finite dimension and the
remark of §2.2 (p. 755) that the results apply within a finite basis;
https://doi.org/10.1051/m2an:2000102. The decrease to $0$ of $\|D_{k+2} - D_k\|$ is stated in
the discussion after Theorem 7 (p. 761). Theorem 7 states that the limit points are critical
points of $\mathcal E$; the aufbau relations for them are the limits of the eigenvalue
equations in the proof of Theorem 7 (p. 766). The source proves the theorem for the
Hartree–Fock map $G$ given by the two-electron integrals. The cited sources do not state it for a
general linear $G$ with the trace symmetry; it is part of the statement to prove. -/
public theorem_wanted cances_le_bris_roothaan (N : ℕ) (hN : 1 ≤ N) (hNb : N < Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℝ) (hh : h.IsSymm)
    (G : Matrix (Fin Nb) (Fin Nb) ℝ →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℝ)
    (hGsymm : ∀ D, D.IsSymm → (G D).IsSymm)
    (hGtr : ∀ D D', D.IsSymm → D'.IsSymm → (G D * D').trace = (G D' * D).trace)
    (γ : ℝ) (hγ : 0 < γ) (D : ℕ → Matrix (Fin Nb) (Fin Nb) ℝ)
    (hD0 : D 0 ∈ densityProjectors Nb N)
    (hstep : ∀ k, IsAufbauProjector N (fockMatrix h G (D k)) (D (k + 1)) γ) :
    (∀ k, twoStateEnergy h G (D (k + 1)) (D (k + 2)) ≤ twoStateEnergy h G (D k) (D (k + 1))) ∧
    (∃ lam : ℝ, Tendsto (fun k => twoStateEnergy h G (D k) (D (k + 1))) atTop (𝓝 lam)) ∧
    Summable (fun k => ((D (k + 2) - D k)ᵀ * (D (k + 2) - D k)).trace) ∧
    Tendsto (fun k => ((D (k + 2) - D k)ᵀ * (D (k + 2) - D k)).trace) atTop (𝓝 0) ∧
    ∀ Dbar Dbar' : Matrix (Fin Nb) (Fin Nb) ℝ,
      MapClusterPt (Dbar, Dbar') atTop (fun k => (D (2 * k), D (2 * k + 1))) →
        IsAufbauProjector N (fockMatrix h G Dbar) Dbar' γ ∧
        IsAufbauProjector N (fockMatrix h G Dbar') Dbar γ ∧
        (Dbar = Dbar' → IsAufbauSolution N h G Dbar)

end WantedExt.Chemistry.MolecularDynamics
