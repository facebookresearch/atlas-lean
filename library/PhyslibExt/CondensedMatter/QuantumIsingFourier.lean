/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingJordanWigner
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.Module

/-!
# Fourier fermions of the quantum Ising chain

## i. Overview

The site operators are the Jordan–Wigner matrices on the computational
basis of `N` qubits. A unit-circle twist multiplies the site operator before
Mathlib's discrete Fourier transform. The periodic twist is `1`; the
antiperiodic twist is `exp(i π / N)`. Sites are numbered from zero.

The factor `1 / sqrt(N)` fixes the normalization of the Fourier operators.
Both boundary conditions use the same `ZMod N` momentum labels, with the
antiperiodic twist shifting the physical momenta by `π / N`.

## ii. Key results

* `inverse_fourier`: the normalized inverse recovers the site operators.
* `fourier_annihilation_creation_car`, `fourier_annihilation_car`, `fourier_creation_car`:
  canonical anticommutation on the original qubit space, for every positive length.
* `boundaryTwist_pow`: odd parity is periodic and even parity antiperiodic.
* `total_occupation_fourier`, `field_hamiltonian_fourier`: the occupation and field terms.
* `hopping_fourier`, `pairing_fourier`: one-site translation and opposite-momentum pairing.
* `sector_hamiltonian_fourier`, `spin_hamiltonian_fourier`: the Hamiltonian and its
  physical parity projection have the Fourier occupation, hopping and pairing expression.
* `spin_hamiltonian_one_site`: the self-bond gives the scalar shift `-J`.

Fourier identities hold for all positive lengths. The complete Hamiltonian formula holds
for `N ≥ 2`, extending (41) beyond the source's even-length convention. Bogoliubov occupation
energy diagonalization and physical parity state counting are further results.

## iii. Table of contents

* A. Twisted Fourier operators on the finite-qubit Hilbert space.
* B. Cyclic translation, hopping and pairing.
* C. Scalar-boundary and physical spin Hamiltonians.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (34)–(47), pp. 12–13)][mbeng2024quantumIsing].
-/

@[expose] public section

open scoped BigOperators

namespace PhyslibExt.CondensedMatter.QuantumIsingFourier

open QuantumIsingJordanWigner

/-! ## A. Twisted Fourier operators on the finite-qubit Hilbert space -/

variable {N : ℕ} [NeZero N]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For each cyclic site label $j$, the site annihilator is $c_j$ using its representative in
$\{0,\ldots,N-1\}$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
noncomputable def siteAnnihilation (j : ZMod N) : Operator N :=
  annihilation ((ZMod.finEquiv N).symm j)

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For each cyclic site label $j$, the site creator is $c_j^\dagger$ using its representative in
$\{0,\ldots,N-1\}$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
noncomputable def siteCreation (j : ZMod N) : Operator N :=
  creation ((ZMod.finEquiv N).symm j)

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

Define the unit-circle twist $t_q$: it is $e^{i\pi/N}$ in even spin parity and $1$ in odd spin
parity.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (37)–(40), pp. 12–13)][mbeng2024quantumIsing].

The source assumes an even number of sites. The odd-length boundary convention is derived here. 
For the zero-length definition, both parity choices give $1$, because real division by zero is
defined to be zero. The physical boundary interpretation requires positive length. -/
noncomputable def boundaryTwist (N : ℕ) (odd : Bool) : Circle :=
  if odd then 1 else Circle.exp (Real.pi / N)

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every unit-circle $t$ and cyclic $k$, the Fourier annihilator is $d_{t,k}$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (38), p. 12)][mbeng2024quantumIsing]. The arbitrary unit-circle twist is generalized here. -/
noncomputable def fourierAnnihilation (q : Circle) (k : ZMod N) : Operator N :=
  (Real.sqrt N : ℂ)⁻¹ •
    ZMod.dft (fun j : ZMod N => (q : ℂ)⁻¹ ^ j.val • siteAnnihilation j) k

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every unit-circle $t$ and cyclic $k$, the Fourier creator is $d_{t,k}^\dagger$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
noncomputable def fourierCreation (q : Circle) (k : ZMod N) : Operator N :=
  (fourierAnnihilation q k).conjTranspose

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every unit-circle $t$ and matrix family $\Psi$, define its inverse transform to be $\mathcal
I_t\Psi$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (38), p. 12)][mbeng2024quantumIsing].

The source assumes even length and the two physical momentum sectors.
Odd lengths and an arbitrary unit-circle twist are derived here. -/
noncomputable def inverseFourier (q : Circle) (Ψ : ZMod N → Operator N)
    (j : ZMod N) : Operator N :=
  (q : ℂ) ^ j.val • ((Real.sqrt N : ℂ) • (ZMod.dft.symm Ψ j))

/-- For a positive integer $N$, use cyclic labels $j,k\in\mathbb Z/N\mathbb Z$
with representatives $\langle j\rangle\in\{0,\ldots,N-1\}$.
On the finite computational function space $\mathbb C^{\{0,1\}^N}$,
let $I$ be the identity, $X_j|x\rangle=|x+e_j\rangle$,
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, and $Y_j=iX_jZ_j$.
Define $a_j=(\prod_{l<j}Z_l)X_j$, $b_j=(\prod_{l<j}Z_l)Y_j$,
$c_j=(a_j+ib_j)/2$, and $c_j^\dagger=(a_j-ib_j)/2$.
For $|t|=1$, set $R=\sqrt N$, $\chi(k)=e^{2\pi ik/N}$,
$C_t(k,j)=R^{-1}t^{-\langle j\rangle}\chi(-jk)$,
$d_{t,k}=\sum_jC_t(k,j)c_j$, and
$T_t\Phi(j)=t^{\langle j\rangle}t\,t^{-\langle j+1\rangle}\Phi(j+1)$.
For $q=0,1$, let $t_0=e^{i\pi/N}$, $t_1=1$,
$p_0(k)=-k-1$, $p_1(k)=-k$, and $\lambda_q(k)=t_q\chi(k)$.
Here $q=0$ is even parity and $q=1$ is odd parity.

For every positive $N$, the complex scalar $\sqrt N$ is nonzero.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma sqrt_ne_zero : (Real.sqrt N : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos N)).ne'

/-- For a positive integer $N$, use cyclic labels $j,k\in\mathbb Z/N\mathbb Z$
with representatives $\langle j\rangle\in\{0,\ldots,N-1\}$.
On the finite computational function space $\mathbb C^{\{0,1\}^N}$,
let $I$ be the identity, $X_j|x\rangle=|x+e_j\rangle$,
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, and $Y_j=iX_jZ_j$.
Define $a_j=(\prod_{l<j}Z_l)X_j$, $b_j=(\prod_{l<j}Z_l)Y_j$,
$c_j=(a_j+ib_j)/2$, and $c_j^\dagger=(a_j-ib_j)/2$.
For $|t|=1$, set $R=\sqrt N$, $\chi(k)=e^{2\pi ik/N}$,
$C_t(k,j)=R^{-1}t^{-\langle j\rangle}\chi(-jk)$,
$d_{t,k}=\sum_jC_t(k,j)c_j$, and
$T_t\Phi(j)=t^{\langle j\rangle}t\,t^{-\langle j+1\rangle}\Phi(j+1)$.
For $q=0,1$, let $t_0=e^{i\pi/N}$, $t_1=1$,
$p_0(k)=-k-1$, $p_1(k)=-k$, and $\lambda_q(k)=t_q\chi(k)$.
Here $q=0$ is even parity and $q=1$ is odd parity.

For all cyclic sites $j,k$, $c_jc_k^\dagger+c_k^\dagger c_j=\delta_{jk}I$, where $\delta_{jk}=1$
exactly when $j=k$ and is zero otherwise.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma site_annihilation_creation_car (j k : ZMod N) :
    siteAnnihilation j * siteCreation k + siteCreation k * siteAnnihilation j =
      if j = k then (1 : Operator N) else 0 := by
  have heq : ((ZMod.finEquiv N).symm j = (ZMod.finEquiv N).symm k) ↔ j = k :=
    (ZMod.finEquiv N).symm.injective.eq_iff
  simpa only [siteAnnihilation, siteCreation, heq] using
    annihilation_creation_car ((ZMod.finEquiv N).symm j) ((ZMod.finEquiv N).symm k)

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every unit-circle $t$ and cyclic $k,j$, the Fourier coefficient is $C_t(k,j)$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
noncomputable def fourierCoefficient (q : Circle) (k j : ZMod N) : ℂ :=
  (Real.sqrt N : ℂ)⁻¹ * (q : ℂ)⁻¹ ^ j.val * ZMod.stdAddChar (-(j * k))

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For cyclic labels $k,l$, $\sum_je^{2\pi ij(l-k)/N}=N\delta_{kl}$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma character_orthogonality (k l : ZMod N) :
    ∑ j : ZMod N, ZMod.stdAddChar (j * (l - k)) =
      if k = l then (N : ℂ) else 0 := by
  simpa only [ZMod.card, sub_eq_zero, Nat.cast_ite, Nat.cast_zero, eq_comm] using
    AddChar.sum_mulShift (ψ := ZMod.stdAddChar) (l - k) (ZMod.isPrimitive_stdAddChar N)

/-- For a positive integer $N$, use cyclic labels $j,k\in\mathbb Z/N\mathbb Z$
with representatives $\langle j\rangle\in\{0,\ldots,N-1\}$.
On the finite computational function space $\mathbb C^{\{0,1\}^N}$,
let $I$ be the identity, $X_j|x\rangle=|x+e_j\rangle$,
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, and $Y_j=iX_jZ_j$.
Define $a_j=(\prod_{l<j}Z_l)X_j$, $b_j=(\prod_{l<j}Z_l)Y_j$,
$c_j=(a_j+ib_j)/2$, and $c_j^\dagger=(a_j-ib_j)/2$.
For $|t|=1$, set $R=\sqrt N$, $\chi(k)=e^{2\pi ik/N}$,
$C_t(k,j)=R^{-1}t^{-\langle j\rangle}\chi(-jk)$,
$d_{t,k}=\sum_jC_t(k,j)c_j$, and
$T_t\Phi(j)=t^{\langle j\rangle}t\,t^{-\langle j+1\rangle}\Phi(j+1)$.
For $q=0,1$, let $t_0=e^{i\pi/N}$, $t_1=1$,
$p_0(k)=-k-1$, $p_1(k)=-k$, and $\lambda_q(k)=t_q\chi(k)$.
Here $q=0$ is even parity and $q=1$ is odd parity.

For each cyclic label $j$, $\overline{\chi(j)}=\chi(-j)$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma character_conj (j : ZMod N) :
    starRingEnd ℂ (ZMod.stdAddChar j) = ZMod.stdAddChar (-j) := by
  rw [AddChar.map_neg_eq_inv]
  have hn : ‖ZMod.stdAddChar j‖ = 1 := Circle.norm_coe (ZMod.toCircle j)
  exact (Complex.inv_eq_conj hn).symm

/-- For a positive integer $N$, use cyclic labels $j,k\in\mathbb Z/N\mathbb Z$
with representatives $\langle j\rangle\in\{0,\ldots,N-1\}$.
On the finite computational function space $\mathbb C^{\{0,1\}^N}$,
let $I$ be the identity, $X_j|x\rangle=|x+e_j\rangle$,
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, and $Y_j=iX_jZ_j$.
Define $a_j=(\prod_{l<j}Z_l)X_j$, $b_j=(\prod_{l<j}Z_l)Y_j$,
$c_j=(a_j+ib_j)/2$, and $c_j^\dagger=(a_j-ib_j)/2$.
For $|t|=1$, set $R=\sqrt N$, $\chi(k)=e^{2\pi ik/N}$,
$C_t(k,j)=R^{-1}t^{-\langle j\rangle}\chi(-jk)$,
$d_{t,k}=\sum_jC_t(k,j)c_j$, and
$T_t\Phi(j)=t^{\langle j\rangle}t\,t^{-\langle j+1\rangle}\Phi(j+1)$.
For $q=0,1$, let $t_0=e^{i\pi/N}$, $t_1=1$,
$p_0(k)=-k-1$, $p_1(k)=-k$, and $\lambda_q(k)=t_q\chi(k)$.
Here $q=0$ is even parity and $q=1$ is odd parity.

For all $|t|=1$ and cyclic $k,j$, $\overline{C_t(k,j)}=R^{-1}t^{\langle j\rangle}\chi(jk)$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma coefficient_conj (q : Circle) (k j : ZMod N) :
    starRingEnd ℂ (fourierCoefficient q k j) =
      (Real.sqrt N : ℂ)⁻¹ * (q : ℂ) ^ j.val * ZMod.stdAddChar (j * k) := by
  have hq : starRingEnd ℂ (q : ℂ) = (q : ℂ)⁻¹ :=
    (Complex.inv_eq_conj q.norm_coe).symm
  simp only [fourierCoefficient, map_mul, map_pow, map_inv₀, Complex.conj_ofReal,
    hq, inv_inv, character_conj, neg_neg]

/-- For a positive integer $N$, use cyclic labels $j,k\in\mathbb Z/N\mathbb Z$
with representatives $\langle j\rangle\in\{0,\ldots,N-1\}$.
On the finite computational function space $\mathbb C^{\{0,1\}^N}$,
let $I$ be the identity, $X_j|x\rangle=|x+e_j\rangle$,
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, and $Y_j=iX_jZ_j$.
Define $a_j=(\prod_{l<j}Z_l)X_j$, $b_j=(\prod_{l<j}Z_l)Y_j$,
$c_j=(a_j+ib_j)/2$, and $c_j^\dagger=(a_j-ib_j)/2$.
For $|t|=1$, set $R=\sqrt N$, $\chi(k)=e^{2\pi ik/N}$,
$C_t(k,j)=R^{-1}t^{-\langle j\rangle}\chi(-jk)$,
$d_{t,k}=\sum_jC_t(k,j)c_j$, and
$T_t\Phi(j)=t^{\langle j\rangle}t\,t^{-\langle j+1\rangle}\Phi(j+1)$.
For $q=0,1$, let $t_0=e^{i\pi/N}$, $t_1=1$,
$p_0(k)=-k-1$, $p_1(k)=-k$, and $\lambda_q(k)=t_q\chi(k)$.
Here $q=0$ is even parity and $q=1$ is odd parity.

For all $|t|=1$ and cyclic $k,l,j$, $C_t(k,j)\overline{C_t(l,j)}=R^{-2}\chi(j(l-k))$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma coefficient_mul_conj (q : Circle) (k l j : ZMod N) :
    fourierCoefficient q k j * starRingEnd ℂ (fourierCoefficient q l j) =
      (Real.sqrt N : ℂ)⁻¹ ^ 2 * ZMod.stdAddChar (j * (l - k)) := by
  rw [coefficient_conj, fourierCoefficient]
  have hp : (q : ℂ)⁻¹ ^ j.val * (q : ℂ) ^ j.val = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (Circle.coe_ne_zero q), one_pow]
  have hc : ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (j * l) =
      ZMod.stdAddChar (j * (l - k)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  calc
    _ = (Real.sqrt N : ℂ)⁻¹ ^ 2 *
        ((q : ℂ)⁻¹ ^ j.val * (q : ℂ) ^ j.val) *
        (ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (j * l)) := by ring
    _ = _ := by rw [hp, mul_one, hc]

/-- For a positive integer $N$, use cyclic labels $j,k\in\mathbb Z/N\mathbb Z$
with representatives $\langle j\rangle\in\{0,\ldots,N-1\}$.
On the finite computational function space $\mathbb C^{\{0,1\}^N}$,
let $I$ be the identity, $X_j|x\rangle=|x+e_j\rangle$,
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, and $Y_j=iX_jZ_j$.
Define $a_j=(\prod_{l<j}Z_l)X_j$, $b_j=(\prod_{l<j}Z_l)Y_j$,
$c_j=(a_j+ib_j)/2$, and $c_j^\dagger=(a_j-ib_j)/2$.
For $|t|=1$, set $R=\sqrt N$, $\chi(k)=e^{2\pi ik/N}$,
$C_t(k,j)=R^{-1}t^{-\langle j\rangle}\chi(-jk)$,
$d_{t,k}=\sum_jC_t(k,j)c_j$, and
$T_t\Phi(j)=t^{\langle j\rangle}t\,t^{-\langle j+1\rangle}\Phi(j+1)$.
For $q=0,1$, let $t_0=e^{i\pi/N}$, $t_1=1$,
$p_0(k)=-k-1$, $p_1(k)=-k$, and $\lambda_q(k)=t_q\chi(k)$.
Here $q=0$ is even parity and $q=1$ is odd parity.

For all $|t|=1$ and cyclic $k,l$, $\sum_jC_t(k,j)\overline{C_t(l,j)}=\delta_{kl}$, where
$\delta_{kl}=1$ exactly when $k=l$ and is zero otherwise.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma coefficient_orthogonality (q : Circle) (k l : ZMod N) :
    ∑ j : ZMod N, fourierCoefficient q k j * starRingEnd ℂ (fourierCoefficient q l j) =
      if k = l then (1 : ℂ) else 0 := by
  simp only [coefficient_mul_conj]
  rw [← Finset.mul_sum, character_orthogonality]
  have hs : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hn : (Real.sqrt N : ℂ)⁻¹ ^ 2 * (N : ℂ) = 1 := by
    rw [← hs, ← mul_pow, inv_mul_cancel₀ (sqrt_ne_zero (N := N)), one_pow]
  split_ifs <;> simp only [hn, mul_zero]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every unit-circle $t$ and cyclic $k$, $d_{t,k}=\sum_jC_t(k,j)c_j$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (38), p. 12)][mbeng2024quantumIsing].

The source assumes even length and the two physical momentum sectors.
Odd lengths and an arbitrary unit-circle twist are derived here. -/
lemma fourierAnnihilation_apply (q : Circle) (k : ZMod N) :
    fourierAnnihilation q k = ∑ j : ZMod N,
      fourierCoefficient q k j • siteAnnihilation j := by
  simp only [fourierAnnihilation, ZMod.dft_apply, Finset.smul_sum, smul_smul,
    fourierCoefficient]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every unit-circle $t$ and cyclic $j$, $\mathcal I_t(d_t)(j)=c_j$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (38), p. 12)][mbeng2024quantumIsing].

The source assumes even length and the two physical momentum sectors.
Odd lengths and an arbitrary unit-circle twist are derived here. -/
theorem inverse_fourier (q : Circle) (j : ZMod N) :
    inverseFourier q (fourierAnnihilation q) j = siteAnnihilation j := by
  have hf : fourierAnnihilation q = (Real.sqrt N : ℂ)⁻¹ •
      ZMod.dft (fun j : ZMod N => (q : ℂ)⁻¹ ^ j.val • siteAnnihilation j) := rfl
  rw [inverseFourier, hf, map_smul]
  simp only [LinearEquiv.symm_apply_apply, Pi.smul_apply, smul_smul]
  have hs : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (sqrt_ne_zero (N := N))
  have hq : (q : ℂ) ≠ 0 := Circle.coe_ne_zero q
  have hp : (q : ℂ) ^ j.val * (q : ℂ)⁻¹ ^ j.val = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
  have hscalar : (q : ℂ) ^ j.val * ((Real.sqrt N : ℂ) *
      ((Real.sqrt N : ℂ)⁻¹ * (q : ℂ)⁻¹ ^ j.val)) = 1 := by
    calc
      _ = ((Real.sqrt N : ℂ) * (Real.sqrt N : ℂ)⁻¹) *
          ((q : ℂ) ^ j.val * (q : ℂ)⁻¹ ^ j.val) := by ring
      _ = 1 := by rw [hs, hp, one_mul]
  rw [hscalar, one_smul]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every cyclic $j$, $c_j^\dagger$ is the adjoint of $c_j$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma site_annihilation_adjoint (j : ZMod N) :
    (siteAnnihilation j).conjTranspose = siteCreation j :=
  annihilation_adjoint ((ZMod.finEquiv N).symm j)

/-- For a positive integer $N$, use cyclic labels $j,k\in\mathbb Z/N\mathbb Z$
with representatives $\langle j\rangle\in\{0,\ldots,N-1\}$.
On the finite computational function space $\mathbb C^{\{0,1\}^N}$,
let $I$ be the identity, $X_j|x\rangle=|x+e_j\rangle$,
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, and $Y_j=iX_jZ_j$.
Define $a_j=(\prod_{l<j}Z_l)X_j$, $b_j=(\prod_{l<j}Z_l)Y_j$,
$c_j=(a_j+ib_j)/2$, and $c_j^\dagger=(a_j-ib_j)/2$.
For $|t|=1$, set $R=\sqrt N$, $\chi(k)=e^{2\pi ik/N}$,
$C_t(k,j)=R^{-1}t^{-\langle j\rangle}\chi(-jk)$,
$d_{t,k}=\sum_jC_t(k,j)c_j$, and
$T_t\Phi(j)=t^{\langle j\rangle}t\,t^{-\langle j+1\rangle}\Phi(j+1)$.
For $q=0,1$, let $t_0=e^{i\pi/N}$, $t_1=1$,
$p_0(k)=-k-1$, $p_1(k)=-k$, and $\lambda_q(k)=t_q\chi(k)$.
Here $q=0$ is even parity and $q=1$ is odd parity.

For all $|t|=1$ and cyclic $k$, $d_{t,k}^\dagger=\sum_j\overline{C_t(k,j)}c_j^\dagger$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma fourierCreation_apply (q : Circle) (k : ZMod N) :
    fourierCreation q k = ∑ j : ZMod N,
      starRingEnd ℂ (fourierCoefficient q k j) • siteCreation j := by
  rw [fourierCreation, fourierAnnihilation_apply, Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_smul, site_annihilation_adjoint]
  rfl

/-- Bilinearity of the anticommutator of two finite linear combinations. -/
private lemma weighted_anticommutator (f g : ZMod N → ℂ)
    (A B : ZMod N → Operator N) :
    (∑ j, f j • A j) * (∑ k, g k • B k) +
      (∑ k, g k • B k) * (∑ j, f j • A j) =
        ∑ j, ∑ k, (f j * g k) • (A j * B k + B k * A j) := by
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every unit-circle $t$ and cyclic $k,l$, $d_{t,k}d_{t,l}^\dagger+d_{t,l}^\dagger
d_{t,k}=\delta_{kl}I$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (38), p. 12)][mbeng2024quantumIsing].

The source assumes even length and the two physical momentum sectors.
Odd lengths and an arbitrary unit-circle twist are derived here. -/
theorem fourier_annihilation_creation_car (q : Circle) (k l : ZMod N) :
    fourierAnnihilation q k * fourierCreation q l +
      fourierCreation q l * fourierAnnihilation q k =
        if k = l then (1 : Operator N) else 0 := by
  rw [fourierAnnihilation_apply, fourierCreation_apply, weighted_anticommutator]
  simp only [site_annihilation_creation_car, smul_ite, smul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_smul, coefficient_orthogonality]
  split_ifs <;> simp

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every unit-circle $t$ and cyclic $k,l$, $d_{t,k}d_{t,l}+d_{t,l}d_{t,k}=0$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (38), p. 12)][mbeng2024quantumIsing].

The source assumes even length and the two physical momentum sectors.
Odd lengths and an arbitrary unit-circle twist are derived here. -/
theorem fourier_annihilation_car (q : Circle) (k l : ZMod N) :
    fourierAnnihilation q k * fourierAnnihilation q l +
      fourierAnnihilation q l * fourierAnnihilation q k = 0 := by
  rw [fourierAnnihilation_apply, fourierAnnihilation_apply, weighted_anticommutator]
  have hcar (j r : ZMod N) :
      siteAnnihilation j * siteAnnihilation r + siteAnnihilation r * siteAnnihilation j = 0 :=
    annihilation_car ((ZMod.finEquiv N).symm j) ((ZMod.finEquiv N).symm r)
  simp only [hcar, smul_zero, Finset.sum_const_zero]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every unit-circle $t$ and cyclic $k,l$, $d_{t,k}^\dagger d_{t,l}^\dagger+d_{t,l}^\dagger
d_{t,k}^\dagger=0$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (38), p. 12)][mbeng2024quantumIsing].

The source assumes even length and the two physical momentum sectors.
Odd lengths and an arbitrary unit-circle twist are derived here. -/
theorem fourier_creation_car (q : Circle) (k l : ZMod N) :
    fourierCreation q k * fourierCreation q l +
      fourierCreation q l * fourierCreation q k = 0 := by
  have h := congrArg Matrix.conjTranspose (fourier_annihilation_car q k l)
  simpa only [fourierCreation, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_zero, add_comm] using h

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For $q\in\{0,1\}$, $t_q^N=-(-1)^q$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(40), pp. 12–13)][mbeng2024quantumIsing].

The source assumes an even number of sites. The identity for odd lengths is derived here. -/
theorem boundaryTwist_pow (odd : Bool) :
    (boundaryTwist N odd : ℂ) ^ N = if odd then 1 else -1 := by
  cases odd
  · simp only [boundaryTwist, Bool.false_eq_true, ↓reduceIte, Circle.coe_exp]
    rw [← Complex.exp_nat_mul]
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have hs : (N : ℂ) * (((Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
        (Real.pi : ℂ) * Complex.I := by
      push_cast
      field_simp
    rw [hs, Complex.exp_pi_mul_I]
  · simp [boundaryTwist]

omit [NeZero N] in
/-- For every natural number $N$, including $N=0$, $(\sqrt N)^2=N$ after embedding both sides into
$\mathbb C$.

Source: this auxiliary algebraic statement is derived here. -/
lemma normalization_sq : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
  exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every unit-circle $t$ and cyclic $j,l$, $\sum_k\overline{C_t(k,j)}C_t(k,l)=\delta_{jl}$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma coefficient_column_orthogonality (q : Circle) (j l : ZMod N) :
    ∑ k : ZMod N, starRingEnd ℂ (fourierCoefficient q k j) * fourierCoefficient q k l =
      if j = l then (1 : ℂ) else 0 := by
  have hterm (k : ZMod N) :
      starRingEnd ℂ (fourierCoefficient q k j) * fourierCoefficient q k l =
        ((Real.sqrt N : ℂ)⁻¹ ^ 2 * ((q : ℂ) ^ j.val * (q : ℂ)⁻¹ ^ l.val)) *
          ZMod.stdAddChar (k * (j - l)) := by
    rw [coefficient_conj, fourierCoefficient]
    have hc : ZMod.stdAddChar (j * k) * ZMod.stdAddChar (-(l * k)) =
        ZMod.stdAddChar (k * (j - l)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    calc
      _ = ((Real.sqrt N : ℂ)⁻¹ ^ 2 * ((q : ℂ) ^ j.val * (q : ℂ)⁻¹ ^ l.val)) *
          (ZMod.stdAddChar (j * k) * ZMod.stdAddChar (-(l * k))) := by ring
      _ = _ := by rw [hc]
  simp only [hterm]
  rw [← Finset.mul_sum, character_orthogonality l j]
  by_cases h : j = l
  · subst l
    rw [ite_eq_left rfl, ite_eq_left rfl, ← mul_pow, mul_inv_cancel₀ (Circle.coe_ne_zero q),
      one_pow, mul_one, ← normalization_sq, ← mul_pow,
      inv_mul_cancel₀ (sqrt_ne_zero (N := N)), one_pow]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]

/-- A unitary Fourier change of variables preserves an operator-valued quadratic pairing. -/
private lemma sum_fourier_pairing (q : Circle) (A B : ZMod N → Operator N) :
    ∑ k : ZMod N, (∑ j : ZMod N, starRingEnd ℂ (fourierCoefficient q k j) • A j) *
      (∑ l : ZMod N, fourierCoefficient q k l • B l) = ∑ j : ZMod N, A j * B j := by
  calc
    _ = ∑ j : ZMod N, ∑ l : ZMod N,
        (∑ k : ZMod N, starRingEnd ℂ (fourierCoefficient q k j) *
          fourierCoefficient q k l) • (A j * B l) := by
      simp only [Finset.sum_mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      ring
    _ = _ := by
      simp only [coefficient_column_orthogonality, ite_smul, one_smul, zero_smul]
      simp

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every unit-circle $t$, $\sum_jc_j^\dagger c_j=\sum_kd_{t,k}^\dagger d_{t,k}$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (38)–(41), pp. 12–13)][mbeng2024quantumIsing].

The source assumes even length and the two physical momentum sectors.
Odd lengths and an arbitrary unit-circle twist are derived here. -/
theorem total_occupation_fourier (q : Circle) :
    ∑ k : ZMod N, fourierCreation q k * fourierAnnihilation q k =
      ∑ j : ZMod N, siteCreation j * siteAnnihilation j := by
  simp only [fourierCreation_apply, fourierAnnihilation_apply]
  exact sum_fourier_pairing q siteCreation siteAnnihilation

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

The even-sector twist satisfies $t_0^2=e^{2\pi i/N}$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma antiperiodic_twist_sq :
    (boundaryTwist N false : ℂ) ^ 2 = ZMod.stdAddChar (1 : ZMod N) := by
  simp only [boundaryTwist, Bool.false_eq_true, ↓reduceIte, Circle.coe_exp]
  rw [← Complex.exp_nat_mul, ← Int.cast_one, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- For every natural $N$, cyclic label $k\in\mathbb Z/N\mathbb Z$ and parity $q=0,1$, define
$p_0(k)=-k-1$ for even parity and $p_1(k)=-k$ for odd parity. For $N=0$, the same formulas
define maps on $\mathbb Z$; no finite-chain interpretation is claimed for that case.

Source: the label formula is derived here using the momentum sectors in [G. B. Mbeng, A.
Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3, (39)–(40), pp.
12–13)][mbeng2024quantumIsing]. The source uses even positive length; odd lengths and the
zero-length label case are derived here. -/
def partner (odd : Bool) (k : ZMod N) : ZMod N := if odd then -k else -k - 1

omit [NeZero N] in
/-- For every natural $N$, parity $q=0,1$ and $k\in\mathbb Z/N\mathbb Z$, $p_q(p_q(k))=k$, where
$p_0(k)=-k-1$ and $p_1(k)=-k$. For $N=0$ the labels are integers and the same involution
identity holds.

Source: the involution is derived here from cyclic-label arithmetic. -/
lemma partner_partner (odd : Bool) (k : ZMod N) : partner odd (partner odd k) = k := by
  cases odd <;> simp [partner]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every sector $q$ and cyclic $k$, define the translation phase $\lambda_{q,k}$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
noncomputable def modePhase (odd : Bool) (k : ZMod N) : ℂ :=
  (boundaryTwist N odd : ℂ) * ZMod.stdAddChar k

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every sector $q$ and cyclic $k$, $\lambda_{q,p_q(k)}=\lambda_{q,k}^{-1}$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma modePhase_partner (odd : Bool) (k : ZMod N) :
    modePhase odd (partner odd k) = (modePhase odd k)⁻¹ := by
  cases odd
  · have hq : (boundaryTwist N false : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have hc : ZMod.stdAddChar (-k - 1) =
        (ZMod.stdAddChar k)⁻¹ * (ZMod.stdAddChar (1 : ZMod N))⁻¹ := by
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
        AddChar.map_neg_eq_inv]
    rw [modePhase, partner, modePhase]
    simp only [Bool.false_eq_true, ↓reduceIte, hc]
    rw [← antiperiodic_twist_sq, pow_two, mul_inv_rev]
    field_simp
  · simp [modePhase, partner, boundaryTwist, AddChar.map_neg_eq_inv]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For real $h$ and every unit-circle $t$, $-h\sum_jZ_j=2h\sum_kd_{t,k}^\dagger d_{t,k}-hNI$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (34)–(41), pp. 12–13)][mbeng2024quantumIsing].

The source assumes even length and the two physical momentum sectors.
Odd lengths and an arbitrary unit-circle twist are derived here. -/
theorem field_hamiltonian_fourier (q : Circle) (h : ℝ) :
    -(h : ℂ) • (∑ j : Fin N, spinZ j) =
      (2 * (h : ℂ)) • (∑ k : ZMod N, fourierCreation q k * fourierAnnihilation q k) -
        ((h : ℂ) * (N : ℂ)) • (1 : Operator N) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have hsite (j : Fin (n + 1)) : spinZ j = (1 : Operator (n + 1)) - (2 : ℂ) • occupation j := by
    rw [occupation_eq]
    module
  have heq : (∑ j : ZMod (n + 1), siteCreation j * siteAnnihilation j) =
      ∑ j : Fin (n + 1), occupation j := rfl
  have hs : (∑ j : Fin (n + 1), spinZ j) =
      ((n + 1 : ℕ) : ℂ) • (1 : Operator (n + 1)) - (2 : ℂ) • (∑ j : Fin (n + 1), occupation j) := by
    simp only [hsite, Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul ℂ]
  rw [total_occupation_fourier, heq, hs]
  module

/-! ## B. Cyclic translation, hopping and pairing -/

/-- For a positive integer $N$, use cyclic labels $j,k\in\mathbb Z/N\mathbb Z$
with representatives $\langle j\rangle\in\{0,\ldots,N-1\}$.
On the finite computational function space $\mathbb C^{\{0,1\}^N}$,
let $I$ be the identity, $X_j|x\rangle=|x+e_j\rangle$,
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, and $Y_j=iX_jZ_j$.
Define $a_j=(\prod_{l<j}Z_l)X_j$, $b_j=(\prod_{l<j}Z_l)Y_j$,
$c_j=(a_j+ib_j)/2$, and $c_j^\dagger=(a_j-ib_j)/2$.
For $|t|=1$, set $R=\sqrt N$, $\chi(k)=e^{2\pi ik/N}$,
$C_t(k,j)=R^{-1}t^{-\langle j\rangle}\chi(-jk)$,
$d_{t,k}=\sum_jC_t(k,j)c_j$, and
$T_t\Phi(j)=t^{\langle j\rangle}t\,t^{-\langle j+1\rangle}\Phi(j+1)$.
For $q=0,1$, let $t_0=e^{i\pi/N}$, $t_1=1$,
$p_0(k)=-k-1$, $p_1(k)=-k$, and $\lambda_q(k)=t_q\chi(k)$.
Here $q=0$ is even parity and $q=1$ is odd parity.

For all $|t|=1$ and cyclic $j$, $t^{\langle j\rangle}t\,t^{-\langle j+1\rangle}$ is $1$ if
$\langle j\rangle+1<N$, and is $t^N$ otherwise.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma advance_coefficient (q : Circle) (j : ZMod N) :
    (q : ℂ) ^ j.val * (q : ℂ) * (q : ℂ)⁻¹ ^ (j + 1).val =
      if j.val + 1 < N then 1 else (q : ℂ) ^ N := by
  have hv : (j + 1).val = (j.val + 1) % N := by
    have heq : j + 1 = ((j.val + 1 : ℕ) : ZMod N) := by
      simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [heq, ZMod.val_natCast]
  have hj := j.val_lt
  by_cases hs : j.val + 1 < N
  · have hq : (q : ℂ) ≠ 0 := Circle.coe_ne_zero q
    rw [ite_eq_left hs, hv, Nat.mod_eq_of_lt hs, ← pow_succ, ← mul_pow,
      mul_inv_cancel₀ hq, one_pow]
  · have hb : j.val + 1 = N := by omega
    rw [ite_eq_right hs, hv, hb, Nat.mod_self, pow_zero, mul_one, ← pow_succ, hb]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For a matrix family $\Phi$ and unit-circle $t$, define its scalar-boundary translation
$T_t\Phi$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
noncomputable def translatedSite (q : Circle) (Φ : ZMod N → Operator N)
    (j : ZMod N) : Operator N :=
  ((q : ℂ) ^ j.val * (q : ℂ) * (q : ℂ)⁻¹ ^ (j + 1).val) • Φ (j + 1)

/-- For a positive integer $N$, use cyclic labels $j,k\in\mathbb Z/N\mathbb Z$
with representatives $\langle j\rangle\in\{0,\ldots,N-1\}$.
On the finite computational function space $\mathbb C^{\{0,1\}^N}$,
let $I$ be the identity, $X_j|x\rangle=|x+e_j\rangle$,
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, and $Y_j=iX_jZ_j$.
Define $a_j=(\prod_{l<j}Z_l)X_j$, $b_j=(\prod_{l<j}Z_l)Y_j$,
$c_j=(a_j+ib_j)/2$, and $c_j^\dagger=(a_j-ib_j)/2$.
For $|t|=1$, set $R=\sqrt N$, $\chi(k)=e^{2\pi ik/N}$,
$C_t(k,j)=R^{-1}t^{-\langle j\rangle}\chi(-jk)$,
$d_{t,k}=\sum_jC_t(k,j)c_j$, and
$T_t\Phi(j)=t^{\langle j\rangle}t\,t^{-\langle j+1\rangle}\Phi(j+1)$.
For $q=0,1$, let $t_0=e^{i\pi/N}$, $t_1=1$,
$p_0(k)=-k-1$, $p_1(k)=-k$, and $\lambda_q(k)=t_q\chi(k)$.
Here $q=0$ is even parity and $q=1$ is odd parity.

For either $q=0,1$, every matrix family $\Phi$ and cyclic $j$, $T_{t_q}\Phi(j)=\Phi(j+1)$ if
$\langle j\rangle+1<N$, and $T_{t_q}\Phi(j)=(-1)^{q+1}\Phi(0)$ otherwise.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma translatedSite_boundary (odd : Bool) (Φ : ZMod N → Operator N) (j : ZMod N) :
    translatedSite (boundaryTwist N odd) Φ j =
      if j.val + 1 < N then Φ (j + 1) else (if odd then (1 : ℂ) else -1) • Φ 0 := by
  rw [translatedSite, advance_coefficient, boundaryTwist_pow]
  have hj := j.val_lt
  by_cases hs : j.val + 1 < N
  · simp [hs]
  · have hb : j.val + 1 = N := by omega
    have hz : j + 1 = (0 : ZMod N) := by
      rw [← ZMod.natCast_zmod_val j, ← Nat.cast_one, ← Nat.cast_add, hb]
      simp
    simp [hs, hz]

/-- For a positive integer $N$, use cyclic labels $j,k\in\mathbb Z/N\mathbb Z$
with representatives $\langle j\rangle\in\{0,\ldots,N-1\}$.
On the finite computational function space $\mathbb C^{\{0,1\}^N}$,
let $I$ be the identity, $X_j|x\rangle=|x+e_j\rangle$,
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, and $Y_j=iX_jZ_j$.
Define $a_j=(\prod_{l<j}Z_l)X_j$, $b_j=(\prod_{l<j}Z_l)Y_j$,
$c_j=(a_j+ib_j)/2$, and $c_j^\dagger=(a_j-ib_j)/2$.
For $|t|=1$, set $R=\sqrt N$, $\chi(k)=e^{2\pi ik/N}$,
$C_t(k,j)=R^{-1}t^{-\langle j\rangle}\chi(-jk)$,
$d_{t,k}=\sum_jC_t(k,j)c_j$, and
$T_t\Phi(j)=t^{\langle j\rangle}t\,t^{-\langle j+1\rangle}\Phi(j+1)$.
For $q=0,1$, let $t_0=e^{i\pi/N}$, $t_1=1$,
$p_0(k)=-k-1$, $p_1(k)=-k$, and $\lambda_q(k)=t_q\chi(k)$.
Here $q=0$ is even parity and $q=1$ is odd parity.

For every cyclic family of matrices $\Phi$ and mode $k$,
$\sum_j\chi(-jk)\Phi(j+1)=\chi(k)\sum_j\chi(-jk)\Phi(j)$. These transforms are unnormalized.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma dft_shift (Φ : ZMod N → Operator N) (k : ZMod N) :
    ZMod.dft (fun j : ZMod N => Φ (j + 1)) k =
      ZMod.stdAddChar k • ZMod.dft Φ k := by
  calc
    _ = ∑ j : ZMod N, ZMod.stdAddChar (-((j - 1) * k)) • Φ j := by
      rw [ZMod.dft_apply]
      let G : ZMod N → Operator N :=
        fun j => ZMod.stdAddChar (-((j - 1) * k)) • Φ j
      calc
        _ = ∑ j : ZMod N, G (j + 1) := by
          apply Finset.sum_congr rfl
          intro j _
          dsimp only [G]
          rw [add_sub_cancel_right]
        _ = _ := Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) G
    _ = _ := by
      rw [ZMod.dft_apply, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_smul, ← AddChar.map_add_eq_mul]
      congr 1
      ring_nf

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every unit-circle $t$, matrix family $\Phi$ and cyclic $k$,
$\sum_jC_t(k,j)T_t\Phi(j)=te^{2\pi ik/N}\sum_jC_t(k,j)\Phi(j)$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (38)–(41), pp. 12–13)][mbeng2024quantumIsing].

The source assumes even length and the two physical momentum sectors.
Odd lengths and an arbitrary unit-circle twist are derived here. -/
lemma fourier_translation (q : Circle) (Φ : ZMod N → Operator N) (k : ZMod N) :
    (∑ j : ZMod N, fourierCoefficient q k j • translatedSite q Φ j) =
      ((q : ℂ) * ZMod.stdAddChar k) •
        (∑ j : ZMod N, fourierCoefficient q k j • Φ j) := by
  have hq : (q : ℂ) ≠ 0 := Circle.coe_ne_zero q
  calc
    _ = (Real.sqrt N : ℂ)⁻¹ • ((q : ℂ) •
        ZMod.dft (fun j : ZMod N => (q : ℂ)⁻¹ ^ (j + 1).val • Φ (j + 1)) k) := by
      simp only [ZMod.dft_apply, Finset.smul_sum, fourierCoefficient, translatedSite,
        smul_smul]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      have hp : (q : ℂ)⁻¹ ^ j.val * (q : ℂ) ^ j.val = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hq, one_pow]
      calc
        _ = ((Real.sqrt N : ℂ)⁻¹ * ((q : ℂ) *
            (ZMod.stdAddChar (-(j * k)) * (q : ℂ)⁻¹ ^ (j + 1).val))) *
              ((q : ℂ)⁻¹ ^ j.val * (q : ℂ) ^ j.val) := by ring
        _ = _ := by rw [hp, mul_one]
    _ = _ := by
      let F : ZMod N → Operator N := fun j => (q : ℂ)⁻¹ ^ j.val • Φ j
      change (Real.sqrt N : ℂ)⁻¹ • ((q : ℂ) •
        ZMod.dft (fun j => F (j + 1)) k) = _
      rw [dft_shift F k]
      dsimp only [F]
      simp only [ZMod.dft_apply, Finset.smul_sum, fourierCoefficient, smul_smul]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      ring

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For either sector $q$, $\sum_jc_j^\dagger T_{t_q}c(j)=\sum_k\lambda_{q,k}d_k^\dagger d_k$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (41), p. 13)][mbeng2024quantumIsing].

The source assumes an even number of sites. The identity for odd lengths is derived here. -/
theorem hopping_fourier (odd : Bool) :
    (∑ j : ZMod N, siteCreation j *
      translatedSite (boundaryTwist N odd) siteAnnihilation j) =
      ∑ k : ZMod N, modePhase odd k •
        (fourierCreation (boundaryTwist N odd) k *
          fourierAnnihilation (boundaryTwist N odd) k) := by
  calc
    _ = ∑ k : ZMod N,
        (∑ j : ZMod N, starRingEnd ℂ (fourierCoefficient (boundaryTwist N odd) k j) •
          siteCreation j) * (∑ l : ZMod N, fourierCoefficient (boundaryTwist N odd) k l •
            translatedSite (boundaryTwist N odd) siteAnnihilation l) :=
      (sum_fourier_pairing (boundaryTwist N odd) siteCreation
        (translatedSite (boundaryTwist N odd) siteAnnihilation)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← fourierCreation_apply, fourier_translation, ← fourierAnnihilation_apply,
        Matrix.mul_smul]
      rfl

/-- For a positive integer $N$, use cyclic labels $j,k\in\mathbb Z/N\mathbb Z$
with representatives $\langle j\rangle\in\{0,\ldots,N-1\}$.
On the finite computational function space $\mathbb C^{\{0,1\}^N}$,
let $I$ be the identity, $X_j|x\rangle=|x+e_j\rangle$,
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, and $Y_j=iX_jZ_j$.
Define $a_j=(\prod_{l<j}Z_l)X_j$, $b_j=(\prod_{l<j}Z_l)Y_j$,
$c_j=(a_j+ib_j)/2$, and $c_j^\dagger=(a_j-ib_j)/2$.
For $|t|=1$, set $R=\sqrt N$, $\chi(k)=e^{2\pi ik/N}$,
$C_t(k,j)=R^{-1}t^{-\langle j\rangle}\chi(-jk)$,
$d_{t,k}=\sum_jC_t(k,j)c_j$, and
$T_t\Phi(j)=t^{\langle j\rangle}t\,t^{-\langle j+1\rangle}\Phi(j+1)$.
For $q=0,1$, let $t_0=e^{i\pi/N}$, $t_1=1$,
$p_0(k)=-k-1$, $p_1(k)=-k$, and $\lambda_q(k)=t_q\chi(k)$.
Here $q=0$ is even parity and $q=1$ is odd parity.

For cyclic $j,k$, $\chi(jk)=\chi(k)^{\langle j\rangle}$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma character_mul (j k : ZMod N) :
    ZMod.stdAddChar (j * k) = ZMod.stdAddChar k ^ j.val := by
  have h : j.val • k = j * k := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  rw [← h, AddChar.map_nsmul_eq_pow]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every sector $q$ and cyclic $k,j$, $C_{t_q}(k,j)=N^{-1/2}\lambda_{q,k}^{-j}$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma coefficient_phase (odd : Bool) (k j : ZMod N) :
    fourierCoefficient (boundaryTwist N odd) k j =
      (Real.sqrt N : ℂ)⁻¹ * (modePhase odd k)⁻¹ ^ j.val := by
  simp only [fourierCoefficient, modePhase, AddChar.map_neg_eq_inv, character_mul,
    inv_pow, mul_inv_rev, mul_pow]
  ring

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every sector $q$ and cyclic $k$, $\overline{\lambda_{q,k}}=\lambda_{q,k}^{-1}$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma modePhase_conj (odd : Bool) (k : ZMod N) :
    starRingEnd ℂ (modePhase odd k) = (modePhase odd k)⁻¹ := by
  have hn : ‖modePhase odd k‖ = 1 := by
    simp [modePhase, ZMod.stdAddChar_apply]
  exact (Complex.inv_eq_conj hn).symm

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every sector $q$ and cyclic $k,j$, $\overline{C_{t_q}(p_q(k),j)}=C_{t_q}(k,j)$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma coefficient_partner_conj (odd : Bool) (k j : ZMod N) :
    starRingEnd ℂ (fourierCoefficient (boundaryTwist N odd) (partner odd k) j) =
      fourierCoefficient (boundaryTwist N odd) k j := by
  simp only [coefficient_phase, map_mul, map_pow, map_inv₀, Complex.conj_ofReal,
    modePhase_conj, inv_inv, modePhase_partner]

/-- For a positive integer $N$, use cyclic labels $j,k\in\mathbb Z/N\mathbb Z$
with representatives $\langle j\rangle\in\{0,\ldots,N-1\}$.
On the finite computational function space $\mathbb C^{\{0,1\}^N}$,
let $I$ be the identity, $X_j|x\rangle=|x+e_j\rangle$,
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, and $Y_j=iX_jZ_j$.
Define $a_j=(\prod_{l<j}Z_l)X_j$, $b_j=(\prod_{l<j}Z_l)Y_j$,
$c_j=(a_j+ib_j)/2$, and $c_j^\dagger=(a_j-ib_j)/2$.
For $|t|=1$, set $R=\sqrt N$, $\chi(k)=e^{2\pi ik/N}$,
$C_t(k,j)=R^{-1}t^{-\langle j\rangle}\chi(-jk)$,
$d_{t,k}=\sum_jC_t(k,j)c_j$, and
$T_t\Phi(j)=t^{\langle j\rangle}t\,t^{-\langle j+1\rangle}\Phi(j+1)$.
For $q=0,1$, let $t_0=e^{i\pi/N}$, $t_1=1$,
$p_0(k)=-k-1$, $p_1(k)=-k$, and $\lambda_q(k)=t_q\chi(k)$.
Here $q=0$ is even parity and $q=1$ is odd parity.

For either $q=0,1$ and cyclic $k$, $\sum_jC_{t_q}(k,j)c_j^\dagger=d_{t_q,p_q(k)}^\dagger$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma creation_partner (odd : Bool) (k : ZMod N) :
    (∑ j : ZMod N, fourierCoefficient (boundaryTwist N odd) k j • siteCreation j) =
      fourierCreation (boundaryTwist N odd) (partner odd k) := by
  simp only [fourierCreation_apply, coefficient_partner_conj]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For either sector $q$, $\sum_jc_j^\dagger T_{t_q}c^\dagger(j)=\sum_k\lambda_{q,k}d_k^\dagger
d_{p_q(k)}^\dagger$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (41), p. 13)][mbeng2024quantumIsing].

The source assumes an even number of sites. The identity for odd lengths is derived here. -/
theorem pairing_fourier (odd : Bool) :
    (∑ j : ZMod N, siteCreation j * translatedSite (boundaryTwist N odd) siteCreation j) =
      ∑ k : ZMod N, modePhase odd k •
        (fourierCreation (boundaryTwist N odd) k *
          fourierCreation (boundaryTwist N odd) (partner odd k)) := by
  calc
    _ = ∑ k : ZMod N,
        (∑ j : ZMod N, starRingEnd ℂ (fourierCoefficient (boundaryTwist N odd) k j) •
          siteCreation j) * (∑ l : ZMod N, fourierCoefficient (boundaryTwist N odd) k l •
            translatedSite (boundaryTwist N odd) siteCreation l) :=
      (sum_fourier_pairing (boundaryTwist N odd) siteCreation
        (translatedSite (boundaryTwist N odd) siteCreation)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← fourierCreation_apply, fourier_translation, creation_partner, Matrix.mul_smul]
      rfl

/-! ## C. Scalar-boundary and physical spin Hamiltonians -/

/-- For a positive integer $N$, use cyclic labels $j,k\in\mathbb Z/N\mathbb Z$
with representatives $\langle j\rangle\in\{0,\ldots,N-1\}$.
On the finite computational function space $\mathbb C^{\{0,1\}^N}$,
let $I$ be the identity, $X_j|x\rangle=|x+e_j\rangle$,
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, and $Y_j=iX_jZ_j$.
Define $a_j=(\prod_{l<j}Z_l)X_j$, $b_j=(\prod_{l<j}Z_l)Y_j$,
$c_j=(a_j+ib_j)/2$, and $c_j^\dagger=(a_j-ib_j)/2$.
For $|t|=1$, set $R=\sqrt N$, $\chi(k)=e^{2\pi ik/N}$,
$C_t(k,j)=R^{-1}t^{-\langle j\rangle}\chi(-jk)$,
$d_{t,k}=\sum_jC_t(k,j)c_j$, and
$T_t\Phi(j)=t^{\langle j\rangle}t\,t^{-\langle j+1\rangle}\Phi(j+1)$.
For $q=0,1$, let $t_0=e^{i\pi/N}$, $t_1=1$,
$p_0(k)=-k-1$, $p_1(k)=-k$, and $\lambda_q(k)=t_q\chi(k)$.
Here $q=0$ is even parity and $q=1$ is odd parity.

For every natural $n$, put $N=n+1$. For arbitrary matrix families $A_j,B_j$ on the $N$-site
computational space and either $q=0,1$, the cyclic sum $\sum_jA_jT_{t_q}B(j)$ is
$\sum_{j=0}^{N-2}A_jB_{j+1}+(-1)^{q+1}A_{N-1}B_0$. For $N=1$ the interior sum is empty and the
closing self-bond is retained.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma sum_translated (n : ℕ) (odd : Bool)
    (A B : Fin (n + 1) → Operator (n + 1)) :
    (∑ j : ZMod (n + 1), A ((ZMod.finEquiv (n + 1)).symm j) *
      translatedSite (boundaryTwist (n + 1) odd)
        (fun l => B ((ZMod.finEquiv (n + 1)).symm l)) j) =
      (∑ j : Fin n, A j.castSucc * B j.succ) +
        (if odd then (1 : ℂ) else -1) • (A (Fin.last n) * B 0) := by
  simp_rw [translatedSite_boundary]
  change (∑ j : Fin (n + 1), A j *
    (if j.val + 1 < n + 1 then B (j + 1) else
      (if odd then (1 : ℂ) else -1) • B 0)) = _
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    have hs : j.castSucc.val + 1 < n + 1 := by simp
    rw [ite_eq_left hs]
    have h1 : (j.val : ZMod (n + 1)) = j.castSucc := by
      simpa only [ZMod.val, Fin.val_castSucc] using
        (ZMod.natCast_zmod_val (n := n + 1) (j.castSucc : ZMod (n + 1)))
    have h2 : ((j.val + 1 : ℕ) : ZMod (n + 1)) = j.succ := by
      simpa only [ZMod.val, Fin.val_succ] using
        (ZMod.natCast_zmod_val (n := n + 1) (j.succ : ZMod (n + 1)))
    have heq : (j.castSucc : ZMod (n + 1)) + 1 = j.succ := by
      rw [← h1, ← h2, Nat.cast_add, Nat.cast_one]
      rfl
    rw [heq]
  · simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, Matrix.mul_smul]

/-- For a positive integer $N$, use cyclic labels $j,k\in\mathbb Z/N\mathbb Z$
with representatives $\langle j\rangle\in\{0,\ldots,N-1\}$.
On the finite computational function space $\mathbb C^{\{0,1\}^N}$,
let $I$ be the identity, $X_j|x\rangle=|x+e_j\rangle$,
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, and $Y_j=iX_jZ_j$.
Define $a_j=(\prod_{l<j}Z_l)X_j$, $b_j=(\prod_{l<j}Z_l)Y_j$,
$c_j=(a_j+ib_j)/2$, and $c_j^\dagger=(a_j-ib_j)/2$.
For $|t|=1$, set $R=\sqrt N$, $\chi(k)=e^{2\pi ik/N}$,
$C_t(k,j)=R^{-1}t^{-\langle j\rangle}\chi(-jk)$,
$d_{t,k}=\sum_jC_t(k,j)c_j$, and
$T_t\Phi(j)=t^{\langle j\rangle}t\,t^{-\langle j+1\rangle}\Phi(j+1)$.
For $q=0,1$, let $t_0=e^{i\pi/N}$, $t_1=1$,
$p_0(k)=-k-1$, $p_1(k)=-k$, and $\lambda_q(k)=t_q\chi(k)$.
Here $q=0$ is even parity and $q=1$ is odd parity.

For every natural $n$, put $N=n+1$. For real $J,h$ and either $q=0,1$, the full-space
scalar-boundary operator $K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0$ is
$-h\sum_jZ_j+iJ\sum_jb_jT_{t_q}a(j)$. All cyclic directed bonds, including the one-site
self-bond, are counted.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma sector_hamiltonian_cyclic (n : ℕ) (J h : ℝ) (odd : Bool) :
    sectorHamiltonian n J h odd =
      -(h : ℂ) • (∑ j : Fin (n + 1), spinZ j) +
        (Complex.I * (J : ℂ)) • (∑ j : ZMod (n + 1),
          majoranaY ((ZMod.finEquiv (n + 1)).symm j) *
            translatedSite (boundaryTwist (n + 1) odd)
              (fun l => majoranaX ((ZMod.finEquiv (n + 1)).symm l)) j) := by
  rw [sum_translated]
  have hf : Complex.I • ((h : ℂ) • (∑ j : Fin (n + 1), majoranaX j * majoranaY j)) =
      -(h : ℂ) • (∑ j : Fin (n + 1), spinZ j) := by
    simp only [majoranaXY_same, ← Finset.smul_sum, smul_smul]
    have hc : Complex.I * ((h : ℂ) * Complex.I) = -(h : ℂ) := by
      calc
        _ = (h : ℂ) * (Complex.I * Complex.I) := by ring
        _ = _ := by rw [Complex.I_mul_I, mul_neg_one]
    rw [hc]
  simp only [sectorHamiltonian, bulkHamiltonian, smul_add]
  rw [hf]
  cases odd <;> simp only [Bool.false_eq_true, ↓reduceIte, smul_smul, mul_one, mul_neg_one]
  all_goals exact add_assoc _ _ _

/-- For any natural $N$ and distinct sites $j,l$, define $a_j=(\prod_{s<j}Z_s)X_j$,
$b_j=(\prod_{s<j}Z_s)Y_j$, $Y_j=iX_jZ_j$, $c_j=(a_j+ib_j)/2$ and $c_j^\dagger=(a_j-ib_j)/2$ on
$\mathbb C^{\{0,1\}^N}$. Then $ib_ja_l=-(c_j^\dagger c_l+c_j^\dagger c_l^\dagger+(c_j^\dagger
c_l+c_j^\dagger c_l^\dagger)^\dagger)$. The assertion is vacuous when there are no two distinct
sites.

Source: this auxiliary algebraic statement is derived here. -/
lemma majorana_bond {N : ℕ} (j l : Fin N) (hne : j ≠ l) :
    Complex.I • (majoranaY j * majoranaX l) =
      -(creation j * annihilation l + creation j * creation l +
        (creation j * annihilation l + creation j * creation l).conjTranspose) := by
  have hx : majoranaX l = annihilation l + creation l := by
    simp only [annihilation, creation]
    module
  have hy : Complex.I • majoranaY j = annihilation j - creation j := by
    simp only [annihilation, creation]
    module
  have ha : annihilation j * annihilation l = -(annihilation l * annihilation j) :=
    eq_neg_of_add_eq_zero_left (annihilation_car j l)
  have hm : annihilation j * creation l = -(creation l * annihilation j) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [ite_eq_right hne] using annihilation_creation_car j l
  have hc (k : Fin N) : (creation k).conjTranspose = annihilation k := by
    rw [← annihilation_adjoint, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.smul_mul, hy, hx]
  simp only [sub_mul, mul_add, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    annihilation_adjoint, hc]
  rw [ha, hm]
  module

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

Define the site bond $b_q^{\rm site}(j)=c_j^\dagger T_{t_q}c(j)+c_j^\dagger
T_{t_q}c^\dagger(j)$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
noncomputable def siteBond (odd : Bool) (j : ZMod N) : Operator N :=
  siteCreation j * translatedSite (boundaryTwist N odd) siteAnnihilation j +
    siteCreation j * translatedSite (boundaryTwist N odd) siteCreation j

/-- For every natural $N$, parity $q=0,1$ and cyclic label $j$, define $s_q(j)=1$ if $\langle
j\rangle+1<N$, and $s_q(j)=(-1)^{q+1}$ otherwise. For positive $N$, $\langle
j\rangle\in\{0,\ldots,N-1\}$ is the chosen representative. For $N=0$, the value used by the
definition is the absolute value of the integer label, so $s_q(j)=(-1)^{q+1}$ for all integer
labels; this case is an algebraic
definition, without a finite-chain interpretation.

Source: the finite-chain boundary convention follows [G. B. Mbeng, A. Russomanno and G. E.
Santoro, *The quantum Ising chain for beginners* (§3, (37), p. 12)][mbeng2024quantumIsing].
The source uses even positive lengths; odd lengths and the zero-length case are defined here.
-/
noncomputable def boundaryCoefficient (odd : Bool) (j : ZMod N) : ℂ :=
  if j.val + 1 < N then 1 else if odd then 1 else -1

omit [NeZero N] in
/-- For any natural $N$, cyclic label $j$ and $q=0,1$, define $s_q(j)=1$ when $\langle
j\rangle+1<N$, and $s_q(j)=(-1)^{q+1}$ otherwise. Then $\overline{s_q(j)}=s_q(j)$. This does not
require a positive length.

Source: this auxiliary algebraic statement is derived here. -/
lemma boundaryCoefficient_star (odd : Bool) (j : ZMod N) :
    star (boundaryCoefficient odd j) = boundaryCoefficient odd j := by
  unfold boundaryCoefficient
  split_ifs <;> simp

/-- For a positive integer $N$, use cyclic labels $j,k\in\mathbb Z/N\mathbb Z$
with representatives $\langle j\rangle\in\{0,\ldots,N-1\}$.
On the finite computational function space $\mathbb C^{\{0,1\}^N}$,
let $I$ be the identity, $X_j|x\rangle=|x+e_j\rangle$,
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, and $Y_j=iX_jZ_j$.
Define $a_j=(\prod_{l<j}Z_l)X_j$, $b_j=(\prod_{l<j}Z_l)Y_j$,
$c_j=(a_j+ib_j)/2$, and $c_j^\dagger=(a_j-ib_j)/2$.
For $|t|=1$, set $R=\sqrt N$, $\chi(k)=e^{2\pi ik/N}$,
$C_t(k,j)=R^{-1}t^{-\langle j\rangle}\chi(-jk)$,
$d_{t,k}=\sum_jC_t(k,j)c_j$, and
$T_t\Phi(j)=t^{\langle j\rangle}t\,t^{-\langle j+1\rangle}\Phi(j+1)$.
For $q=0,1$, let $t_0=e^{i\pi/N}$, $t_1=1$,
$p_0(k)=-k-1$, $p_1(k)=-k$, and $\lambda_q(k)=t_q\chi(k)$.
Here $q=0$ is even parity and $q=1$ is odd parity.

For either $q=0,1$, every matrix family $\Phi$ and cyclic $j$, $T_{t_q}\Phi(j)=s_q(j)\Phi(j+1)$,
where $s_q(j)=1$ in the interior and $(-1)^{q+1}$ at the closing bond.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma translatedSite_scalar (odd : Bool) (Φ : ZMod N → Operator N) (j : ZMod N) :
    translatedSite (boundaryTwist N odd) Φ j = boundaryCoefficient odd j • Φ (j + 1) := by
  rw [translatedSite, advance_coefficient, boundaryTwist_pow]
  rfl

omit [NeZero N] in
/-- For every natural $N\ge2$ and cyclic $j\in\mathbb Z/N\mathbb Z$, $j\ne j+1$. No separate
positivity hypothesis is needed.

Source: this auxiliary algebraic statement is derived here. -/
lemma neighbor_ne (hN : 2 ≤ N) (j : ZMod N) : j ≠ j + 1 := by
  have h1 : (1 : ZMod N) ≠ 0 := by
    have hv : (1 : ZMod N).val = 1 := by
      simpa only [Nat.cast_one] using
        (ZMod.val_natCast_of_lt (by omega : 1 < N))
    intro hz
    rw [hz, ZMod.val_zero] at hv
    omega
  intro hj
  exact h1 (add_left_cancel (hj.symm.trans (add_zero j).symm))

/-- For a positive integer $N$, use cyclic labels $j,k\in\mathbb Z/N\mathbb Z$
with representatives $\langle j\rangle\in\{0,\ldots,N-1\}$.
On the finite computational function space $\mathbb C^{\{0,1\}^N}$,
let $I$ be the identity, $X_j|x\rangle=|x+e_j\rangle$,
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, and $Y_j=iX_jZ_j$.
Define $a_j=(\prod_{l<j}Z_l)X_j$, $b_j=(\prod_{l<j}Z_l)Y_j$,
$c_j=(a_j+ib_j)/2$, and $c_j^\dagger=(a_j-ib_j)/2$.
For $|t|=1$, set $R=\sqrt N$, $\chi(k)=e^{2\pi ik/N}$,
$C_t(k,j)=R^{-1}t^{-\langle j\rangle}\chi(-jk)$,
$d_{t,k}=\sum_jC_t(k,j)c_j$, and
$T_t\Phi(j)=t^{\langle j\rangle}t\,t^{-\langle j+1\rangle}\Phi(j+1)$.
For $q=0,1$, let $t_0=e^{i\pi/N}$, $t_1=1$,
$p_0(k)=-k-1$, $p_1(k)=-k$, and $\lambda_q(k)=t_q\chi(k)$.
Here $q=0$ is even parity and $q=1$ is odd parity.

For $N\ge2$, either $q=0,1$ and cyclic $j$, define $B_q(j)=c_j^\dagger T_{t_q}c(j)+c_j^\dagger
T_{t_q}c^\dagger(j)$. Then $ib_jT_{t_q}a(j)=-(B_q(j)+B_q(j)^\dagger)$, including the signed
closing directed bond.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma site_majorana_bond (hN : 2 ≤ N) (odd : Bool) (j : ZMod N) :
    Complex.I • (majoranaY ((ZMod.finEquiv N).symm j) *
      translatedSite (boundaryTwist N odd)
        (fun l => majoranaX ((ZMod.finEquiv N).symm l)) j) =
      -(siteBond odd j + (siteBond odd j).conjTranspose) := by
  have hn : (ZMod.finEquiv N).symm j ≠ (ZMod.finEquiv N).symm (j + 1) := by
    exact fun h => neighbor_ne hN j ((ZMod.finEquiv N).symm.injective h)
  have hm := majorana_bond ((ZMod.finEquiv N).symm j)
    ((ZMod.finEquiv N).symm (j + 1)) hn
  simp only [translatedSite_scalar, siteBond, Matrix.mul_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, boundaryCoefficient_star]
  rw [smul_comm, hm]
  simp only [siteCreation, siteAnnihilation, smul_neg, smul_add,
    Matrix.conjTranspose_add]

/-- For a positive integer $N$, use cyclic labels $j,k\in\mathbb Z/N\mathbb Z$
with representatives $\langle j\rangle\in\{0,\ldots,N-1\}$.
On the finite computational function space $\mathbb C^{\{0,1\}^N}$,
let $I$ be the identity, $X_j|x\rangle=|x+e_j\rangle$,
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, and $Y_j=iX_jZ_j$.
Define $a_j=(\prod_{l<j}Z_l)X_j$, $b_j=(\prod_{l<j}Z_l)Y_j$,
$c_j=(a_j+ib_j)/2$, and $c_j^\dagger=(a_j-ib_j)/2$.
For $|t|=1$, set $R=\sqrt N$, $\chi(k)=e^{2\pi ik/N}$,
$C_t(k,j)=R^{-1}t^{-\langle j\rangle}\chi(-jk)$,
$d_{t,k}=\sum_jC_t(k,j)c_j$, and
$T_t\Phi(j)=t^{\langle j\rangle}t\,t^{-\langle j+1\rangle}\Phi(j+1)$.
For $q=0,1$, let $t_0=e^{i\pi/N}$, $t_1=1$,
$p_0(k)=-k-1$, $p_1(k)=-k$, and $\lambda_q(k)=t_q\chi(k)$.
Here $q=0$ is even parity and $q=1$ is odd parity.

For $N\ge2$ and either $q=0,1$, put $B_q(j)=c_j^\dagger T_{t_q}c(j)+c_j^\dagger
T_{t_q}c^\dagger(j)$. Then $i\sum_jb_jT_{t_q}a(j)=-(\sum_jB_q(j)+(\sum_jB_q(j))^\dagger)$; every
cyclic directed bond is retained.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma cyclic_majorana_bonds (hN : 2 ≤ N) (odd : Bool) :
    Complex.I • (∑ j : ZMod N, majoranaY ((ZMod.finEquiv N).symm j) *
      translatedSite (boundaryTwist N odd)
        (fun l => majoranaX ((ZMod.finEquiv N).symm l)) j) =
      -((∑ j : ZMod N, siteBond odd j) +
        (∑ j : ZMod N, siteBond odd j).conjTranspose) := by
  simp only [Finset.smul_sum, site_majorana_bond hN, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, Matrix.conjTranspose_sum]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

Define the momentum bond $B_{q,k}$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
noncomputable def momentumBond (odd : Bool) (k : ZMod N) : Operator N :=
  modePhase odd k • (fourierCreation (boundaryTwist N odd) k *
    fourierAnnihilation (boundaryTwist N odd) k +
      fourierCreation (boundaryTwist N odd) k *
        fourierCreation (boundaryTwist N odd) (partner odd k))

/-- For a positive integer $N$, use cyclic labels $j,k\in\mathbb Z/N\mathbb Z$
with representatives $\langle j\rangle\in\{0,\ldots,N-1\}$.
On the finite computational function space $\mathbb C^{\{0,1\}^N}$,
let $I$ be the identity, $X_j|x\rangle=|x+e_j\rangle$,
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, and $Y_j=iX_jZ_j$.
Define $a_j=(\prod_{l<j}Z_l)X_j$, $b_j=(\prod_{l<j}Z_l)Y_j$,
$c_j=(a_j+ib_j)/2$, and $c_j^\dagger=(a_j-ib_j)/2$.
For $|t|=1$, set $R=\sqrt N$, $\chi(k)=e^{2\pi ik/N}$,
$C_t(k,j)=R^{-1}t^{-\langle j\rangle}\chi(-jk)$,
$d_{t,k}=\sum_jC_t(k,j)c_j$, and
$T_t\Phi(j)=t^{\langle j\rangle}t\,t^{-\langle j+1\rangle}\Phi(j+1)$.
For $q=0,1$, let $t_0=e^{i\pi/N}$, $t_1=1$,
$p_0(k)=-k-1$, $p_1(k)=-k$, and $\lambda_q(k)=t_q\chi(k)$.
Here $q=0$ is even parity and $q=1$ is odd parity.

For either $q=0,1$, let $B_q(j)=c_j^\dagger T_{t_q}c(j)+c_j^\dagger T_{t_q}c^\dagger(j)$ and
$M_q(k)=\lambda_q(k)(d_{t_q,k}^\dagger d_{t_q,k}+d_{t_q,k}^\dagger d_{t_q,p_q(k)}^\dagger)$.
Then $\sum_jB_q(j)=\sum_kM_q(k)$ for every positive $N$, including $N=1$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
lemma bond_sum_fourier (odd : Bool) :
    (∑ j : ZMod N, siteBond odd j) = ∑ k : ZMod N, momentumBond odd k := by
  simp only [siteBond, Finset.sum_add_distrib]
  rw [hopping_fourier, pairing_fourier]
  simp only [momentumBond, smul_add, Finset.sum_add_distrib]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For $N=n+1\ge2$, real $J,h$ and either sector $q$, $K_q=L_q$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (41), p. 13)][mbeng2024quantumIsing]. Odd lengths and exceptional momenta are included
here.

The source uses an even number of sites. The identities for odd lengths are derived here. -/
theorem sector_hamiltonian_fourier (n : ℕ) (hn : 1 ≤ n) (J h : ℝ) (odd : Bool) :
    sectorHamiltonian n J h odd =
      (2 * (h : ℂ)) • (∑ k : ZMod (n + 1),
        fourierCreation (boundaryTwist (n + 1) odd) k *
          fourierAnnihilation (boundaryTwist (n + 1) odd) k) -
        ((h : ℂ) * ((n + 1 : ℕ) : ℂ)) • (1 : Operator (n + 1)) -
          (J : ℂ) • ((∑ k : ZMod (n + 1), momentumBond odd k) +
            (∑ k : ZMod (n + 1), momentumBond odd k).conjTranspose) := by
  rw [sector_hamiltonian_cyclic, field_hamiltonian_fourier (boundaryTwist (n + 1) odd)]
  have hN : 2 ≤ n + 1 := by omega
  let B : Operator (n + 1) := ∑ j : ZMod (n + 1),
    majoranaY ((ZMod.finEquiv (n + 1)).symm j) *
      translatedSite (boundaryTwist (n + 1) odd)
        (fun l => majoranaX ((ZMod.finEquiv (n + 1)).symm l)) j
  have hi : (Complex.I * (J : ℂ)) • B = (J : ℂ) • (Complex.I • B) := by
    rw [smul_smul, mul_comm Complex.I (J : ℂ)]
  dsimp only [B] at hi
  rw [hi, cyclic_majorana_bonds hN odd, bond_sum_fourier]
  simp only [smul_neg, sub_eq_add_neg]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For real $J,h$, the one-site periodic spin Hamiltonian is $H=-JI-hZ_0$.

Source: the displayed auxiliary identity is derived here from finite matrix/Fourier algebra.
Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(41), pp. 12–13)][mbeng2024quantumIsing].
The source uses even lengths and the two physical momentum sectors; odd lengths and arbitrary
unit-circle twists, when present in this statement, are derived here. -/
theorem spin_hamiltonian_one_site (J h : ℝ) :
    spinHamiltonian 0 J h = -(J : ℂ) • (1 : Operator 1) - (h : ℂ) • spinZ 0 := by
  unfold spinHamiltonian openSpinHamiltonian
  change -(J : ℂ) • (∑ j : Fin 0, spinX j.castSucc * spinX j.succ) -
    (h : ℂ) • (∑ j : Fin 1, spinZ j) - (J : ℂ) • (spinX (0 : Fin 1) * spinX 0) = _
  rw [Fin.sum_univ_zero, Fin.sum_univ_one, spinX_square]
  module

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For $N=n+1\ge1$ and real $J,h$, define the Fourier Hamiltonian $L_q$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (41), p. 13)][mbeng2024quantumIsing].

The source uses even lengths. The Fourier Hamiltonian for odd lengths is defined here. -/
noncomputable def momentumHamiltonian (n : ℕ) (J h : ℝ) (odd : Bool) : Operator (n + 1) :=
  (2 * (h : ℂ)) • (∑ k : ZMod (n + 1),
    fourierCreation (boundaryTwist (n + 1) odd) k *
      fourierAnnihilation (boundaryTwist (n + 1) odd) k) -
    ((h : ℂ) * ((n + 1 : ℕ) : ℂ)) • (1 : Operator (n + 1)) -
      (J : ℂ) • ((∑ k : ZMod (n + 1), momentumBond odd k) +
        (∑ k : ZMod (n + 1), momentumBond odd k).conjTranspose)

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define


$$
C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.
$$


The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define


$$
H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.
$$


The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$


Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For $N=n+1\ge2$, real $J,h$ and either sector $q$, $HP_q=L_qP_q$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§2, (31)–(33), p. 11; §3, (41), p. 13)][mbeng2024quantumIsing].

The source uses an even number of sites. The identities for odd lengths are derived here. -/
theorem spin_hamiltonian_fourier (n : ℕ) (hn : 1 ≤ n) (J h : ℝ) (odd : Bool) :
    spinHamiltonian n J h * parityProjector (n + 1) odd =
      momentumHamiltonian n J h odd * parityProjector (n + 1) odd := by
  rw [sector_boundary, sector_hamiltonian_fourier n hn J h odd]
  rfl

end PhyslibExt.CondensedMatter.QuantumIsingFourier
