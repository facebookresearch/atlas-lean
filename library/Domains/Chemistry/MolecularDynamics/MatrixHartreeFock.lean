/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Hartree–Fock theory in a finite orthonormal basis

Density matrices of $N$ electrons in an orthonormal real basis of $N_b$ spin orbitals, the Fock
matrix and the two-state energy that the Roothaan iteration decreases.

## Conventions

* Matrices are real $N_b \times N_b$ matrices with rows and columns numbered from $0$.
* The two-electron part $G$ is any real-linear map of matrices; for Hartree–Fock,
  $G(D)_{ij} = \sum_{k,l} \big((ij|kl) - (il|kj)\big) D_{kl}$.

## References

* E. Cancès and C. Le Bris, *On the convergence of SCF algorithms for the Hartree-Fock
  equations*, ESAIM: Mathematical Modelling and Numerical Analysis 34 (2000), 749–774, §2.2
  and §3, Theorem 7; https://doi.org/10.1051/m2an:2000102.
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.MolecularDynamics

variable {Nb : ℕ}

/-- The set $\mathcal P_N$ of real symmetric $N_b \times N_b$ matrices $D$ with $D^2 = D$ and
$\operatorname{tr} D = N$: the orthogonal projectors of rank $N$, the density matrices of
Slater determinants of $N$ electrons in the basis.

Source: E. Cancès and C. Le Bris, *On the convergence of SCF algorithms for the Hartree-Fock
equations*, ESAIM: Mathematical Modelling and Numerical Analysis 34 (2000), 749–774, §2.2, the
density operators on which the algorithms act, within a finite basis;
https://doi.org/10.1051/m2an:2000102. -/
def densityProjectors (Nb N : ℕ) : Set (Matrix (Fin Nb) (Fin Nb) ℝ) :=
  {D | D.IsSymm ∧ D * D = D ∧ D.trace = N}

/-- The Fock matrix $F(D) = h + G(D)$ of a core Hamiltonian matrix $h$ and a two-electron map
$G$.

Source: E. Cancès and C. Le Bris, *On the convergence of SCF algorithms for the Hartree-Fock
equations*, ESAIM: Mathematical Modelling and Numerical Analysis 34 (2000), 749–774, §2.2, the
Roothaan algorithm, whose pseudo-Fock operator is the Fock operator of the last iterate;
https://doi.org/10.1051/m2an:2000102. -/
def fockMatrix (h : Matrix (Fin Nb) (Fin Nb) ℝ)
    (G : Matrix (Fin Nb) (Fin Nb) ℝ →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℝ)
    (D : Matrix (Fin Nb) (Fin Nb) ℝ) : Matrix (Fin Nb) (Fin Nb) ℝ :=
  h + G D

/-- The two-state energy
$\mathcal E(D, D') = \operatorname{tr}(hD) + \operatorname{tr}(hD') + \operatorname{tr}(G(D)D')$.

Source: E. Cancès and C. Le Bris, *On the convergence of SCF algorithms for the Hartree-Fock
equations*, ESAIM: Mathematical Modelling and Numerical Analysis 34 (2000), 749–774, §3, the
functional of Theorem 7; https://doi.org/10.1051/m2an:2000102. -/
def twoStateEnergy (h : Matrix (Fin Nb) (Fin Nb) ℝ)
    (G : Matrix (Fin Nb) (Fin Nb) ℝ →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℝ)
    (D D' : Matrix (Fin Nb) (Fin Nb) ℝ) : ℝ :=
  (h * D).trace + (h * D').trace + (G D * D').trace

end Domains.Chemistry.MolecularDynamics
