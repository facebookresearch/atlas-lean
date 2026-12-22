/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingJordanWigner
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
# Exact energy spectrum of the two-site quantum Ising chain

## i. Overview

The periodic two-site transverse-field Ising Hamiltonian retains both directed
bonds, so the coupling is `-2 J X₀ X₁`. Its computational basis has an even
parity block and an odd parity block. This module uses the spin matrices
from `QuantumIsingJordanWigner`.

## ii. Key results

* `spin_hamiltonian_blocks`: the spin matrix splits into its even and odd blocks.
* `spin_charpoly`, `energy_roots`: its characteristic polynomial and four roots with multiplicity.
* `spin_spectrum_iff`, `spin_hasEigenvalue_iff`: the four energies `±2√(J² + h²)` and `±2J`.
* `ground_energy`: the lowest energy, including zero-field and zero-coupling degeneracies.

## iii. Table of contents

* A. Finite parity blocks and their energy scale.
* B. Characteristic polynomial, energy roots and ground energy.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16)–(20), pp. 8–9; §2, (23)–(33), pp. 9–11)][mbeng2024quantumIsing].
The two-site calculation is an explicit finite specialization of that Hamiltonian.
-/

@[expose] public section

namespace PhyslibExt.CondensedMatter.QuantumIsingSpectrum

open PhyslibExt.CondensedMatter.QuantumIsingJordanWigner
open scoped BigOperators

/-! ## A. Finite parity blocks and their energy scale -/

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

The even-parity matrix is $A$ on $|00\rangle,|11\rangle$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (23), p. 9][mbeng2024quantumIsing].
The two-site matrix calculation and its degenerate cases are derived here. -/
def evenBlock (J h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-2 * (h : ℂ), -2 * (J : ℂ); -2 * (J : ℂ), 2 * (h : ℂ)]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

The odd-parity matrix is $B$ on $|10\rangle,|01\rangle$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (23), p. 9][mbeng2024quantumIsing].
The two-site matrix calculation and its degenerate cases are derived here. -/
def oddBlock (J : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -2 * (J : ℂ); -2 * (J : ℂ), 0]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

Define the real radius $R=\sqrt{J^2+h^2}$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (23), p. 9][mbeng2024quantumIsing].
The two-site matrix calculation and its degenerate cases are derived here. -/
noncomputable def energyRadius (J h : ℝ) : ℝ := Real.sqrt (J ^ 2 + h ^ 2)

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

The two even labels map respectively to $|00\rangle,|11\rangle$, and the two odd labels to
$|10\rangle,|01\rangle$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (23), p. 9][mbeng2024quantumIsing].
The two-site matrix calculation and its degenerate cases are derived here. -/
def parityState : (Fin 2 ⊕ Fin 2) → Basis 2
  | .inl i => fun _ => if i = 0 then 0 else 1
  | .inr i => fun j => if j = i then 1 else 0

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

The bijection $U$ orders the four computational states as
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (23), p. 9][mbeng2024quantumIsing].
The two-site matrix calculation and its degenerate cases are derived here. -/
def parityBasis : (Fin 2 ⊕ Fin 2) ≃ Basis 2 where
  toFun := parityState
  invFun := fun v => if v 0 = v 1 then .inl (if v 0 = 0 then 0 else 1)
                    else .inr (if v 0 = 1 then 0 else 1)
  left_inv := by decide
  right_inv := by decide

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

For $i\in\{0,1\}$, the even label $i$ has both occupation bits equal to $i$ under $U$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (23), p. 9][mbeng2024quantumIsing].
The two-site matrix calculation and its degenerate cases are derived here. -/
lemma parity_basis_even (i : Fin 2) :
    parityBasis (.inl i) = (fun _ => if i = 0 then 0 else 1 : Basis 2) := by
  rfl

private lemma val_one : (1 : ZMod 2).val = 1 := by decide

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

For all real $J,h$, reindexing $H$ by $U$ gives $A\oplus B$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§2, (23), p.
9)][mbeng2024quantumIsing].
The two-site matrix calculation and its degenerate cases are derived here. -/
theorem spin_hamiltonian_blocks (J h : ℝ) :
    Matrix.reindex parityBasis.symm parityBasis.symm (spinHamiltonian 1 J h) =
      Matrix.fromBlocks (evenBlock J h) 0 0 (oddBlock J) := by
  classical
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.reindex_apply, parityBasis, parityState, spinHamiltonian,
      openSpinHamiltonian, Fin.sum_univ_one, Fin.sum_univ_two, spinXX_apply, spinZ_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      evenBlock, oddBlock, Matrix.fromBlocks, siteMask, val_one,
      funext_iff, Fin.forall_fin_two] <;>
    norm_num [Fin.sum_univ_two, Fin.forall_fin_two, val_one,
      show (2 : ZMod 2) = 0 from by decide,
      show (2 : Basis 2) = 0 from by decide, Fin.forall_fin_succ, Fin.sum_univ_succ] <;> ring_nf
  all_goals split_ifs with hh
  all_goals try (exfalso; clear J h; revert hh; decide)
  all_goals ring

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

For all real $J,h$, $\det(zI-A)=z^2-4(J^2+h^2)$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (23), p. 9][mbeng2024quantumIsing].
The two-site matrix calculation and its degenerate cases are derived here. -/
lemma evenBlock_charpoly (J h : ℝ) :
    (evenBlock J h).charpoly = Polynomial.X ^ 2 -
      Polynomial.C (4 * ((J : ℂ) ^ 2 + (h : ℂ) ^ 2)) := by
  norm_num [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply, evenBlock,
    map_mul, map_add, map_pow, map_ofNat]
  ring

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

For all real $J$, $\det(zI-B)=z^2-4J^2$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (23), p. 9][mbeng2024quantumIsing].
The two-site matrix calculation and its degenerate cases are derived here. -/
lemma oddBlock_charpoly (J : ℝ) :
    (oddBlock J).charpoly = Polynomial.X ^ 2 - Polynomial.C (4 * (J : ℂ) ^ 2) := by
  norm_num [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply, oddBlock,
    map_mul, map_add, map_pow, map_ofNat]
  ring

/-! ## B. Characteristic polynomial, energy roots and ground energy -/

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

For all real $J,h$, $\det(zI-H)=(z^2-4(J^2+h^2))(z^2-4J^2)$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§2, (23), p.
9)][mbeng2024quantumIsing].
The two-site matrix calculation and its degenerate cases are derived here. -/
theorem spin_charpoly (J h : ℝ) :
    (spinHamiltonian 1 J h).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C (4 * ((J : ℂ) ^ 2 + (h : ℂ) ^ 2))) *
      (Polynomial.X ^ 2 - Polynomial.C (4 * (J : ℂ) ^ 2)) := by
  rw [← Matrix.charpoly_reindex parityBasis.symm, spin_hamiltonian_blocks,
    Matrix.charpoly_fromBlocks_zero₁₂, evenBlock_charpoly, oddBlock_charpoly]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

For all real $J,h$, $0\le R=\sqrt{J^2+h^2}$.

Source: the square-root inequality is derived here from real arithmetic. The Ising conventions
follow [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*,
arXiv:2009.09208v2 (2024), §2, (23), p. 9][mbeng2024quantumIsing]. -/
lemma energyRadius_nonneg (J h : ℝ) : 0 ≤ energyRadius J h := by
  exact Real.sqrt_nonneg _

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

For all real $J,h$, $R^2=J^2+h^2$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (23), p. 9][mbeng2024quantumIsing].
The two-site matrix calculation and its degenerate cases are derived here. -/
lemma energyRadius_sq (J h : ℝ) : energyRadius J h ^ 2 = J ^ 2 + h ^ 2 := by
  exact Real.sq_sqrt (add_nonneg (sq_nonneg J) (sq_nonneg h))

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

Define the multiset $\{-2R,2R,-2J,2J\}$ in $\mathbb C$, retaining repeated entries.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (23), p. 9][mbeng2024quantumIsing].
The two-site matrix calculation and its degenerate cases are derived here. -/
noncomputable def energies (J h : ℝ) : Multiset ℂ :=
  {-2 * (energyRadius J h : ℂ), 2 * (energyRadius J h : ℂ), -2 * (J : ℂ), 2 * (J : ℂ)}

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

For all real $J,h$, $\det(zI-H)=(z+2R)(z-2R)(z+2J)(z-2J)$, including repeated factors.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (23), p. 9][mbeng2024quantumIsing].
The two-site matrix calculation and its degenerate cases are derived here. -/
lemma spin_charpoly_factor (J h : ℝ) :
    (spinHamiltonian 1 J h).charpoly =
      (Polynomial.X - Polynomial.C (-2 * (energyRadius J h : ℂ))) *
      (Polynomial.X - Polynomial.C (2 * (energyRadius J h : ℂ))) *
      (Polynomial.X - Polynomial.C (-2 * (J : ℂ))) *
      (Polynomial.X - Polynomial.C (2 * (J : ℂ))) := by
  have hr : (energyRadius J h : ℂ) ^ 2 = (J : ℂ) ^ 2 + (h : ℂ) ^ 2 := by
    exact_mod_cast energyRadius_sq J h
  have hR : Polynomial.C (energyRadius J h : ℂ) ^ 2 =
      Polynomial.C (J : ℂ) ^ 2 + Polynomial.C (h : ℂ) ^ 2 := by
    simpa only [map_pow, map_add] using congrArg (Polynomial.C : ℂ → Polynomial ℂ) hr
  rw [spin_charpoly]
  simp only [map_mul, map_add, map_pow, map_neg, map_ofNat]
  rw [← hR]
  ring

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

For all real $J,h$, the roots of $\det(zI-H)$ are the multiset $\{-2R,2R,-2J,2J\}$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§2, (23), p.
9)][mbeng2024quantumIsing].
The two-site matrix calculation and its degenerate cases are derived here. -/
theorem energy_roots (J h : ℝ) :
    (spinHamiltonian 1 J h).charpoly.roots = energies J h := by
  have hp : (spinHamiltonian 1 J h).charpoly =
      ((energies J h).map (fun e => Polynomial.X - Polynomial.C e)).prod := by
    rw [spin_charpoly_factor]
    simp [energies]
    ring
  rw [hp, Polynomial.roots_multiset_prod_X_sub_C]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

For all real $J,h$ and $z\in\mathbb C$, $z$ belongs to the spectrum of $H$ exactly when
$z\in\{-2R,2R,-2J,2J\}$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§2, (23), p.
9)][mbeng2024quantumIsing].
The two-site matrix calculation and its degenerate cases are derived here. -/
theorem spin_spectrum_iff (J h : ℝ) (E : ℂ) :
    E ∈ spectrum ℂ (spinHamiltonian 1 J h) ↔
      E = -2 * (energyRadius J h : ℂ) ∨ E = 2 * (energyRadius J h : ℂ) ∨
      E = -2 * (J : ℂ) ∨ E = 2 * (J : ℂ) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (Matrix.charpoly_monic (spinHamiltonian 1 J h)).ne_zero,
    energy_roots]
  simp [energies]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

For all real $J,h$ and $z\in\mathbb C$, a nonzero vector $v$ with $Hv=zv$ exists exactly when
$z\in\{-2R,2R,-2J,2J\}$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§2, (23), p.
9)][mbeng2024quantumIsing].
The two-site matrix calculation and its degenerate cases are derived here. -/
theorem spin_hasEigenvalue_iff (J h : ℝ) (E : ℂ) :
    Module.End.HasEigenvalue (spinHamiltonian 1 J h).toLin' E ↔
      E = -2 * (energyRadius J h : ℂ) ∨ E = 2 * (energyRadius J h : ℂ) ∨
      E = -2 * (J : ℂ) ∨ E = 2 * (J : ℂ) := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin', spin_spectrum_iff]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

For real $J,h,E$, the complex scalar $E$ belongs to the spectrum of $H$ exactly when
$E\in\{-2R,2R,-2J,2J\}$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§2, (23), p.
9)][mbeng2024quantumIsing].
The two-site matrix calculation and its degenerate cases are derived here. -/
theorem real_spectrum_iff (J h E : ℝ) :
    (E : ℂ) ∈ spectrum ℂ (spinHamiltonian 1 J h) ↔
      E = -2 * energyRadius J h ∨ E = 2 * energyRadius J h ∨
      E = -2 * J ∨ E = 2 * J := by
  rw [spin_spectrum_iff]
  norm_cast

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

For all real $J,h$, $|J|\le R$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (23), p. 9][mbeng2024quantumIsing].
The two-site matrix calculation and its degenerate cases are derived here. -/
lemma energyRadius_ge_abs (J h : ℝ) : |J| ≤ energyRadius J h := by
  have hr := energyRadius_sq J h
  have hn := energyRadius_nonneg J h
  have ha := abs_nonneg J
  nlinarith [sq_abs J, sq_nonneg h]

/-- On the finite computational function space $\mathcal H_N=\mathbb C^{\{0,1\}^N}$, use the basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

For $N=2$ and real $J,h$, let $H=-2JX_0X_1-h(Z_0+Z_1)$ on two qubits,
with both directed ring bonds retained. In the order
$|00\rangle,|11\rangle,|10\rangle,|01\rangle$,
set $A=\begin{pmatrix}-2h&-2J\\-2J&2h\end{pmatrix}$,
$B=\begin{pmatrix}0&-2J\\-2J&0\end{pmatrix}$ and $R=\sqrt{J^2+h^2}$.
Let $U$ denote this reordering of the computational basis.

For all real $J,h$, $-2R$ is the least real scalar in the spectrum of $H$; zero coupling and
repeated levels are included.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§2, (23), p.
9)][mbeng2024quantumIsing].
The two-site matrix calculation and its degenerate cases are derived here. -/
theorem ground_energy (J h : ℝ) :
    IsLeast {E : ℝ | (E : ℂ) ∈ spectrum ℂ (spinHamiltonian 1 J h)}
      (-2 * energyRadius J h) := by
  constructor
  · exact (real_spectrum_iff J h _).mpr (Or.inl rfl)
  · intro E hE
    have hR := energyRadius_nonneg J h
    have hJ := energyRadius_ge_abs J h
    have hl := neg_abs_le J
    have hu := le_abs_self J
    rcases (real_spectrum_iff J h E).mp hE with h | h | h | h <;> rw [h] <;> linarith

end PhyslibExt.CondensedMatter.QuantumIsingSpectrum
