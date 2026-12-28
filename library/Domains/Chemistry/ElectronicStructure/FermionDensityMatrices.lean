/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Fermion density matrices on a finite-dimensional one-particle space

The one-particle space is $\mathbb C^d$ with standard basis $e_0, \dots, e_{d-1}$, and there are
$N = n + 1$ fermions. A vector of $(\mathbb C^d)^{\otimes N}$ is a complex function $\Psi(x)$ of
$x = (x_0, \dots, x_n) \in \{0, \dots, d - 1\}^N$, and an operator on it is a matrix with rows
and columns indexed by such $x$. A fermion state is antisymmetric under permutations of
$x_0, \dots, x_n$.

## Conventions

The fermion number is written $n + 1$, so it is at least $1$. The one-particle reduced density
matrix is normalized to have trace $N$. Spectra are listed in decreasing order.

## References

* M. Altunbulak and A. Klyachko, *The Pauli Principle Revisited*, Communications in
  Mathematical Physics 282 (2008), 287–322, §1, footnote 1, and §3; numbers from
  arXiv:0802.0918v1.
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.ElectronicStructure

open scoped ComplexOrder

/-- A complex matrix $\Gamma$ indexed by $\{0, \dots, d - 1\}^N$, $N = n + 1$, is an
$N$-fermion density matrix: it is positive semidefinite, has trace $1$, and satisfies
$\Gamma(x \circ \sigma, y) = \operatorname{sgn}(\sigma)\,\Gamma(x, y)$ for every permutation
$\sigma$ of $\{0, \dots, n\}$ and all $x, y$, where $(x \circ \sigma)_i = x_{\sigma(i)}$.

Source: M. Altunbulak and A. Klyachko, *The Pauli Principle Revisited*, Communications in
Mathematical Physics 282 (2008), 287–322, §3.1, the paragraph before Proposition 1 (a mixed
state as a nonnegative operator of trace $1$), on the fermion space of §1; numbers from
arXiv:0802.0918v1; https://doi.org/10.1007/s00220-008-0552-z. -/
def IsFermionDensityMatrix (n d : ℕ)
    (Γ : Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ) : Prop :=
  Γ.PosSemidef ∧ Γ.trace = 1 ∧
    ∀ (σ : Equiv.Perm (Fin (n + 1))) (x y : Fin (n + 1) → Fin d),
      Γ (x ∘ σ) y = ((Equiv.Perm.sign σ : ℤ) : ℂ) * Γ x y

/-- A complex function $\Psi$ on $\{0, \dots, d - 1\}^N$, $N = n + 1$, is a normalized pure
$N$-fermion state: $\Psi(x \circ \sigma) = \operatorname{sgn}(\sigma)\,\Psi(x)$ for every
permutation $\sigma$ and every $x$, and $\sum_x|\Psi(x)|^2 = 1$.

Source: M. Altunbulak and A. Klyachko, *The Pauli Principle Revisited*, Communications in
Mathematical Physics 282 (2008), 287–322, §3.2.1, the pure states $|\psi\rangle\langle\psi|$ of
inequality (32); numbers from arXiv:0802.0918v1; https://doi.org/10.1007/s00220-008-0552-z. -/
def IsFermionPureState (n d : ℕ) (Ψ : (Fin (n + 1) → Fin d) → ℂ) : Prop :=
  (∀ (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → Fin d),
    Ψ (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * Ψ x) ∧ ∑ x, ‖Ψ x‖ ^ 2 = 1

/-- The one-particle reduced density matrix of a matrix $\Gamma$ indexed by
$\{0, \dots, d - 1\}^N$, $N = n + 1$, normalized to trace $N$ when $\Gamma$ has trace $1$:
its $(i, j)$ entry is $N\sum_r\Gamma\big((i, r), (j, r)\big)$, the sum over
$r \in \{0, \dots, d - 1\}^n$, where $(i, r) = (i, r_1, \dots, r_n)$.

Source: M. Altunbulak and A. Klyachko, *The Pauli Principle Revisited*, Communications in
Mathematical Physics 282 (2008), 287–322, §1, footnote 1 (the normalization to trace $N$);
numbers from arXiv:0802.0918v1; https://doi.org/10.1007/s00220-008-0552-z. -/
def fermionOneRDM {n d : ℕ} (Γ : Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ((n + 1 : ℕ) : ℂ) *
    ∑ r : Fin n → Fin d,
      Γ (Fin.cons i r : Fin (n + 1) → Fin d) (Fin.cons j r : Fin (n + 1) → Fin d)

/-- The matrix $|\Psi\rangle\langle\Psi|$ of a vector $\Psi$ indexed by
$\{0, \dots, d - 1\}^N$, $N = n + 1$, with entries $\Psi(x)\,\overline{\Psi(y)}$.

Source: M. Altunbulak and A. Klyachko, *The Pauli Principle Revisited*, Communications in
Mathematical Physics 282 (2008), 287–322, §3.2.1, the pure states $|\psi\rangle\langle\psi|$ of
inequality (32); numbers from arXiv:0802.0918v1; https://doi.org/10.1007/s00220-008-0552-z. -/
def pureDensityMatrix {n d : ℕ} (Ψ : (Fin (n + 1) → Fin d) → ℂ) :
    Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ :=
  Matrix.vecMulVec Ψ (star Ψ)

/-- A real vector $\lambda = (\lambda_0, \dots, \lambda_{d-1})$ is the decreasingly ordered
spectrum of a complex $d \times d$ matrix $\gamma$: $\lambda_0 \ge \dots \ge \lambda_{d-1}$
and $\gamma = U\operatorname{diag}(\lambda)U^*$ for a unitary $U$.

Source: M. Altunbulak and A. Klyachko, *The Pauli Principle Revisited*, Communications in
Mathematical Physics 282 (2008), 287–322, §1, the sentence before Eq. (1) (the spectrum arranged
in non-increasing order); numbers from arXiv:0802.0918v1;
https://doi.org/10.1007/s00220-008-0552-z. -/
def IsOrderedSpectrum {d : ℕ} (γ : Matrix (Fin d) (Fin d) ℂ) (lam : Fin d → ℝ) : Prop :=
  Antitone lam ∧ ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
    γ = U * Matrix.diagonal (fun i => (lam i : ℂ)) * star U

/-- The Slater determinant of the columns $c_0, \dots, c_n$ of a $d \times d$ matrix $U$:
$\Phi(x) = (N!)^{-1/2}\det\big[U_{x_l, c_m}\big]_{0 \le l, m \le n}$, $N = n + 1$.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics
158 (2003), 509–576, §3, Eq. (24); https://doi.org/10.4007/annals.2003.158.509. The source does
not state the finite-dimensional case. -/
def slaterDeterminant {n d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (c : Fin (n + 1) → Fin d)
    (x : Fin (n + 1) → Fin d) : ℂ :=
  ((Real.sqrt (Nat.factorial (n + 1)))⁻¹ : ℝ) * (Matrix.of fun l m => U (x l) (c m)).det

/-- The set $\Sigma_{N, d} \subseteq \mathbb R^d$, $N = n + 1$, of decreasingly ordered spectra
of one-particle reduced density matrices of normalized pure $N$-fermion states on
$\mathbb C^d$.

Source: M. Altunbulak and A. Klyachko, *The Pauli Principle Revisited*, Communications in
Mathematical Physics 282 (2008), 287–322, §3.2.2, the pure moment polytope; numbers from
arXiv:0802.0918v1; https://doi.org/10.1007/s00220-008-0552-z. -/
def pureStateSpectra (n d : ℕ) : Set (Fin d → ℝ) :=
  {lam | ∃ Ψ, IsFermionPureState n d Ψ ∧
    IsOrderedSpectrum (fermionOneRDM (pureDensityMatrix Ψ)) lam}

end Domains.Chemistry.ElectronicStructure
