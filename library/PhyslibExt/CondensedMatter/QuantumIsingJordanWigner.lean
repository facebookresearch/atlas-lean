/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Quantum.PauliXZ
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Jordan–Wigner transformation of the quantum Ising chain

## i. Overview

The Hilbert space is the finite computational basis of `N` qubits. Pauli and
Jordan–Wigner operators are complex matrices on this basis, using the existing XZ
Pauli representation. The bit `0` has spin `Z = +1` and no fermion; the bit `1` has
spin `Z = -1` and one fermion.

For the periodic chain, the interaction is `-J X_j X_(j+1)` and the transverse field
is `-h Z_j`. A chain with `n + 1` sites retains its last-to-first bond, including
the self-bond at `n = 0` and the two directed bonds at `n = 1`.

## ii. Key results

* `annihilation_creation_car`, `annihilation_car`, `creation_car`: concrete fermion CAR.
* `annihilation_adjoint`, `occupation_eq`: complex adjoints and the site occupation matrix.
* `spin_hamiltonian_eq`: the periodic spin Hamiltonian equals the Majorana expression.
* `parity_hamiltonian`, `spin_hamiltonian_adjoint`: parity conservation and self-adjointness.
* `sector_boundary`: the even sector has the antiperiodic sign, the odd sector the periodic sign.
* `parity_block_decomposition`: the two projected blocks reconstruct the Hamiltonian.

Diagonalization, the energy spectrum and thermal traces are separate results.

## iii. Table of contents

* A. Computational-basis Pauli and Jordan–Wigner matrices.
* B. Ising Hamiltonians and parity sectors.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16)–(20), pp. 8–9; §2, (23)–(33), pp. 9–11)][mbeng2024quantumIsing].
-/

@[expose] public section

open scoped BigOperators

namespace PhyslibExt.CondensedMatter.QuantumIsingJordanWigner

open MathlibExt.Quantum.PauliXZ

/-! ## A. Computational-basis Pauli and Jordan–Wigner matrices -/

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

The computational labels are $\{0,1\}^N$, with $0$ empty and $1$ occupied.

Source: defined here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing].
The finite matrix formulation and this definition are introduced here. -/
abbrev Basis (N : ℕ) := Fin N → ZMod 2

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

The operator space is the algebra $M_{2^N}(\mathbb C)$ on these labels.

Source: defined here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing].
The finite matrix formulation and this definition are introduced here. -/
abbrev Operator (N : ℕ) := Matrix (Basis N) (Basis N) ℂ

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For a site $j$, define $(e_j)_r=1$ when $r=j$ and $0$ otherwise.

Source: defined here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing].
The finite matrix formulation and this definition are introduced here. -/
def siteMask {N : ℕ} (j : Fin N) : Basis N := fun k => if k = j then 1 else 0

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For a site $j$, define $(f_j)_r=1$ when $r<j$ and $0$ otherwise.

Source: defined here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing].
The finite matrix formulation and this definition are introduced here. -/
def prefixMask {N : ℕ} (j : Fin N) : Basis N := fun k => if k < j then 1 else 0

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

The site spin-flip operator is $X_j$.

Source: defined here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing].
The finite matrix formulation and this definition are introduced here. -/
noncomputable def spinX {N : ℕ} (j : Fin N) : Operator N := pauliXZ (siteMask j) 0

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

The site diagonal spin operator is $Z_j$, with eigenvalue $+1$ on an empty bit.

Source: defined here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing].
The finite matrix formulation and this definition are introduced here. -/
noncomputable def spinZ {N : ℕ} (j : Fin N) : Operator N := pauliXZ 0 (siteMask j)

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

The first site Majorana is $a_j$.

Source: defined here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§1, (16), p. 8)][mbeng2024quantumIsing].
The finite matrix formulation and this definition are introduced here. -/
noncomputable def majoranaX {N : ℕ} (j : Fin N) : Operator N :=
  pauliXZ (siteMask j) (prefixMask j)

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

The second site Majorana is $b_j$.

Source: defined here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§1, (16), p. 8)][mbeng2024quantumIsing].
The finite matrix formulation and this definition are introduced here. -/
noncomputable def majoranaY {N : ℕ} (j : Fin N) : Operator N :=
  Complex.I • pauliXZ (siteMask j) (prefixMask j + siteMask j)

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

The site annihilator is $c_j=(a_j+ib_j)/2$.

Source: defined here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing].
The finite matrix formulation and this definition are introduced here. -/
noncomputable def annihilation {N : ℕ} (j : Fin N) : Operator N :=
  (1 / 2 : ℂ) • (majoranaX j + Complex.I • majoranaY j)

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

The site creator is $c_j^\dagger=(a_j-ib_j)/2$.

Source: defined here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing].
The finite matrix formulation and this definition are introduced here. -/
noncomputable def creation {N : ℕ} (j : Fin N) : Operator N :=
  (1 / 2 : ℂ) • (majoranaX j - Complex.I • majoranaY j)

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

The site occupation is $c_j^\dagger c_j$.

Source: defined here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing].
The finite matrix formulation and this definition are introduced here. -/
noncomputable def occupation {N : ℕ} (j : Fin N) : Operator N :=
  creation j * annihilation j

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

Total parity is $P=\prod_jZ_j$, including $P=I$ for $N=0$.

Source: defined here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing].
The finite matrix formulation and this definition are introduced here. -/
noncomputable def parity (N : ℕ) : Operator N := pauliXZ 0 (fun _ => 1)

private lemma bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  exact (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x

private lemma bit_add_self (x : ZMod 2) : x + x = 0 := by
  rcases bit_cases x with rfl | rfl <;> decide

private lemma mask_add_self {N : ℕ} (v : Basis N) : v + v = 0 := by
  funext k
  exact bit_add_self (v k)

private lemma phase (s : ZMod 2) : (-1 : ℂ) ^ s.val = if s = 0 then 1 else -1 := by
  have v1 : (1 : ZMod 2).val = 1 := by decide
  rcases bit_cases s with rfl | rfl <;> norm_num [v1]

private lemma pauli_zero (N : ℕ) : pauliXZ (0 : Basis N) 0 = (1 : Operator N) := by
  classical
  ext y x
  simp [pauliXZ_apply, Matrix.one_apply]

private lemma dot_site {N : ℕ} (v : Basis N) (j : Fin N) : v ⬝ᵥ siteMask j = v j := by
  classical
  simp [dotProduct, siteMask, mul_ite]

private def stringMask {N : ℕ} (j : Fin N) (b : Bool) : Basis N :=
  prefixMask j + if b then siteMask j else 0

private noncomputable def core {N : ℕ} (j : Fin N) (b : Bool) : Operator N :=
  pauliXZ (siteMask j) (stringMask j b)

private lemma core_square {N : ℕ} (j : Fin N) (b : Bool) :
    core j b * core j b = (if b then (-1 : ℂ) else 1) • (1 : Operator N) := by
  unfold core
  rw [pauliXZ_mul, dot_site, mask_add_self, mask_add_self, pauli_zero]
  cases b <;> simp [stringMask, prefixMask, siteMask, phase]

private lemma core_swap {N : ℕ} (j k : Fin N) (b c : Bool) (hjk : j ≠ k) :
    core j b * core k c = -(core k c * core j b) := by
  unfold core
  rw [pauliXZ_mul, pauliXZ_mul, dot_site, dot_site]
  have hkj : k ≠ j := Ne.symm hjk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hn : ¬ k < j := not_lt_of_gt hlt
    cases b <;> cases c <;>
      simp [stringMask, prefixMask, siteMask, hjk, hkj, hlt, hn, phase, add_comm]
  · have hn : ¬ j < k := not_lt_of_gt hgt
    cases b <;> cases c <;>
      simp [stringMask, prefixMask, siteMask, hjk, hkj, hgt, hn, phase, add_comm]

private lemma majoranaX_core {N : ℕ} (j : Fin N) : majoranaX j = core j false := by
  simp [majoranaX, core, stringMask]

private lemma majoranaY_core {N : ℕ} (j : Fin N) : majoranaY j = Complex.I • core j true := by
  simp [majoranaY, core, stringMask]

/-- For $N\in\mathbb N$ let $B_N=(\mathbb Z/2\mathbb Z)^N$ be the computational labels and let all
operators be complex matrices on $B_N$, with identity $I$. For a site $j$,
$X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, with bit addition modulo
two. Put $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$, $b_j=(\prod_{r<j}Z_r)Y_j$ and
$P=\prod_jZ_j$. For $q\in\{0,1\}$ set $P_q=(I+(-1)^qP)/2$, where $q=0$ is even fermion parity
and $q=1$ is odd. Statements with a site label require that site to exist.

For every site $j$, $a_j^2=I$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16), p. 8; §2, (27)–(28), p. 10)][mbeng2024quantumIsing] supplies the spin, fermion and
parity conventions. This finite-matrix identity is derived here. -/
lemma majoranaX_square {N : ℕ} (j : Fin N) : majoranaX j * majoranaX j = 1 := by
  rw [majoranaX_core, core_square]
  simp

/-- For $N\in\mathbb N$ let $B_N=(\mathbb Z/2\mathbb Z)^N$ be the computational labels and let all
operators be complex matrices on $B_N$, with identity $I$. For a site $j$,
$X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, with bit addition modulo
two. Put $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$, $b_j=(\prod_{r<j}Z_r)Y_j$ and
$P=\prod_jZ_j$. For $q\in\{0,1\}$ set $P_q=(I+(-1)^qP)/2$, where $q=0$ is even fermion parity
and $q=1$ is odd. Statements with a site label require that site to exist.

For every site $j$, $b_j^2=I$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16), p. 8; §2, (27)–(28), p. 10)][mbeng2024quantumIsing] supplies the spin, fermion and
parity conventions. This finite-matrix identity is derived here. -/
lemma majoranaY_square {N : ℕ} (j : Fin N) : majoranaY j * majoranaY j = 1 := by
  rw [majoranaY_core, Matrix.smul_mul, Matrix.mul_smul, smul_smul, core_square]
  simp [Complex.I_mul_I]

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For every site $j$, $a_jb_j=iZ_j$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are
derived here. -/
theorem majoranaXY_same {N : ℕ} (j : Fin N) :
    majoranaX j * majoranaY j = Complex.I • spinZ j := by
  unfold majoranaX majoranaY spinZ
  rw [Matrix.mul_smul, pauliXZ_mul, dot_site]
  have hz : prefixMask j + (prefixMask j + siteMask j) = siteMask j := by
    rw [← add_assoc, mask_add_self, zero_add]
  simp [prefixMask, mask_add_self, hz]

/-- For $N\in\mathbb N$ let $B_N=(\mathbb Z/2\mathbb Z)^N$ be the computational labels and let all
operators be complex matrices on $B_N$, with identity $I$. For a site $j$,
$X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, with bit addition modulo
two. Put $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$, $b_j=(\prod_{r<j}Z_r)Y_j$ and
$P=\prod_jZ_j$. For $q\in\{0,1\}$ set $P_q=(I+(-1)^qP)/2$, where $q=0$ is even fermion parity
and $q=1$ is odd. Statements with a site label require that site to exist.

For every site $j$, $b_ja_j=-iZ_j$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16), p. 8; §2, (27)–(28), p. 10)][mbeng2024quantumIsing] supplies the spin, fermion and
parity conventions. This finite-matrix identity is derived here. -/
lemma majoranaYX_same {N : ℕ} (j : Fin N) :
    majoranaY j * majoranaX j = (-Complex.I) • spinZ j := by
  unfold majoranaX majoranaY spinZ
  rw [Matrix.smul_mul, pauliXZ_mul, dot_site]
  have hz : (prefixMask j + siteMask j) + prefixMask j = siteMask j := by
    rw [add_comm (prefixMask j) (siteMask j), add_assoc, mask_add_self, add_zero]
  simp [prefixMask, siteMask, mask_add_self, hz, phase]

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For all sites $j,k$, $a_ja_k+a_ka_j=2\delta_{jk}I$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§1, p. 6; (16), p.
8)][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are derived
here. -/
theorem majoranaX_car {N : ℕ} (j k : Fin N) :
    majoranaX j * majoranaX k + majoranaX k * majoranaX j =
      if j = k then (2 : ℂ) • (1 : Operator N) else 0 := by
  by_cases hjk : j = k
  · subst k
    classical
    simp only [majoranaX_square]
    ext y x
    by_cases hxy : y = x <;>
      norm_num [Matrix.smul_apply, smul_eq_mul, hxy]
  · rw [ite_eq_right hjk]
    simp only [majoranaX_core]
    rw [core_swap j k false false hjk]
    simp

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For all sites $j,k$, $a_jb_k+b_ka_j=0$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are
derived here. -/
theorem majoranaXY_car {N : ℕ} (j k : Fin N) :
    majoranaX j * majoranaY k + majoranaY k * majoranaX j = 0 := by
  by_cases hjk : j = k
  · subst k
    rw [majoranaXY_same, majoranaYX_same]
    module
  · simp only [majoranaX_core, majoranaY_core, Matrix.mul_smul, Matrix.smul_mul,
      ← smul_add]
    rw [core_swap j k false true hjk]
    simp

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For all sites $j,k$, $b_jb_k+b_kb_j=2\delta_{jk}I$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§1, p. 6; (16), p.
8)][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are derived
here. -/
theorem majoranaY_car {N : ℕ} (j k : Fin N) :
    majoranaY j * majoranaY k + majoranaY k * majoranaY j =
      if j = k then (2 : ℂ) • (1 : Operator N) else 0 := by
  by_cases hjk : j = k
  · subst k
    classical
    simp only [majoranaY_square]
    ext y x
    by_cases hxy : y = x <;>
      norm_num [Matrix.smul_apply, smul_eq_mul, hxy]
  · rw [ite_eq_right hjk]
    simp only [majoranaY_core, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [core_swap j k true true hjk]
    simp

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For all sites $j,k$, $c_jc_k^\dagger+c_k^\dagger c_j=\delta_{jk}I$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§1, p. 6)][mbeng2024quantumIsing]. The
finite matrix formulation and the displayed result are derived here. -/
theorem annihilation_creation_car {N : ℕ} (j k : Fin N) :
    annihilation j * creation k + creation k * annihilation j =
      if j = k then (1 : Operator N) else 0 := by
  calc
    _ = (1 / 4 : ℂ) • (majoranaX j * majoranaX k + majoranaX k * majoranaX j) +
        (1 / 4 : ℂ) • (majoranaY j * majoranaY k + majoranaY k * majoranaY j) +
        (Complex.I / 4) • (majoranaX k * majoranaY j + majoranaY j * majoranaX k) -
        (Complex.I / 4) • (majoranaX j * majoranaY k + majoranaY k * majoranaX j) := by
      simp only [annihilation, creation, Matrix.smul_mul, Matrix.mul_smul,
        add_mul, mul_add, sub_mul, mul_sub]
      simp only [smul_smul]
      match_scalars <;> ring_nf <;> norm_num [pow_two, Complex.I_mul_I]
    _ = _ := by
      rw [majoranaX_car, majoranaY_car, majoranaXY_car, majoranaXY_car]
      by_cases hjk : j = k <;> simp [hjk]
      module

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For all sites $j,k$, $c_jc_k+c_kc_j=0$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§1, p. 6)][mbeng2024quantumIsing]. The
finite matrix formulation and the displayed result are derived here. -/
theorem annihilation_car {N : ℕ} (j k : Fin N) :
    annihilation j * annihilation k + annihilation k * annihilation j = 0 := by
  calc
    _ = (1 / 4 : ℂ) • (majoranaX j * majoranaX k + majoranaX k * majoranaX j) -
        (1 / 4 : ℂ) • (majoranaY j * majoranaY k + majoranaY k * majoranaY j) +
        (Complex.I / 4) • (majoranaX j * majoranaY k + majoranaY k * majoranaX j) +
        (Complex.I / 4) • (majoranaX k * majoranaY j + majoranaY j * majoranaX k) := by
      simp only [annihilation, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add]
      simp only [smul_smul]
      match_scalars <;> ring_nf <;> norm_num [pow_two, Complex.I_mul_I]
    _ = _ := by
      rw [majoranaX_car, majoranaY_car, majoranaXY_car, majoranaXY_car]
      module

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For all sites $j,k$, $c_j^\dagger c_k^\dagger+c_k^\dagger c_j^\dagger=0$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§1, p. 6)][mbeng2024quantumIsing]. The
finite matrix formulation and the displayed result are derived here. -/
theorem creation_car {N : ℕ} (j k : Fin N) :
    creation j * creation k + creation k * creation j = 0 := by
  calc
    _ = (1 / 4 : ℂ) • (majoranaX j * majoranaX k + majoranaX k * majoranaX j) -
        (1 / 4 : ℂ) • (majoranaY j * majoranaY k + majoranaY k * majoranaY j) -
        (Complex.I / 4) • (majoranaX j * majoranaY k + majoranaY k * majoranaX j) -
        (Complex.I / 4) • (majoranaX k * majoranaY j + majoranaY j * majoranaX k) := by
      simp only [creation, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub]
      simp only [smul_smul]
      match_scalars <;> ring_nf <;> norm_num [pow_two, Complex.I_mul_I]
    _ = _ := by
      rw [majoranaX_car, majoranaY_car, majoranaXY_car, majoranaXY_car]
      module

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For each site $j$, $c_j^\dagger c_j=(I-Z_j)/2$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§1, (16), p. 8)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. -/
theorem occupation_eq {N : ℕ} (j : Fin N) :
    occupation j = (1 / 2 : ℂ) • (1 - spinZ j) := by
  unfold occupation annihilation creation
  simp only [Matrix.smul_mul, Matrix.mul_smul, mul_add, sub_mul]
  rw [majoranaX_square, majoranaY_square, majoranaXY_same, majoranaYX_same]
  simp only [smul_smul]
  match_scalars <;> ring_nf <;> norm_num [pow_two, Complex.I_mul_I]

private lemma phase_add (s t : ZMod 2) :
    (-1 : ℂ) ^ (s + t).val = (-1 : ℂ) ^ s.val * (-1 : ℂ) ^ t.val := by
  have v1 : (1 : ZMod 2).val = 1 := by decide
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  have v2 : (2 : ZMod 2).val = 0 := by decide
  rcases bit_cases s with rfl | rfl <;> rcases bit_cases t with rfl | rfl <;>
    norm_num [v1, v2, h2]

private lemma pauli_adjoint {N : ℕ} (a b : Basis N) :
    (pauliXZ a b).conjTranspose = (-1 : ℂ) ^ (b ⬝ᵥ a).val • pauliXZ a b := by
  classical
  ext y x
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, pauliXZ_apply]
  have hiff : (x = y + a) ↔ (y = x + a) := by
    constructor <;> intro h
    · rw [h, add_assoc, mask_add_self, add_zero]
    · rw [h, add_assoc, mask_add_self, add_zero]
  by_cases h : y = x + a
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    have hd : b ⬝ᵥ y = b ⬝ᵥ x + b ⬝ᵥ a := by rw [h, dotProduct_add]
    rw [hd, phase_add]
    simp only [star_mul, star_pow, star_neg, star_one]
  · rw [ite_eq_right (fun hh => h (hiff.mp hh)), ite_eq_right h]
    simp

/-- For $N\in\mathbb N$ let $B_N=(\mathbb Z/2\mathbb Z)^N$ be the computational labels and let all
operators be complex matrices on $B_N$, with identity $I$. For a site $j$,
$X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, with bit addition modulo
two. Put $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$, $b_j=(\prod_{r<j}Z_r)Y_j$ and
$P=\prod_jZ_j$. For $q\in\{0,1\}$ set $P_q=(I+(-1)^qP)/2$, where $q=0$ is even fermion parity
and $q=1$ is odd. Statements with a site label require that site to exist.

For every site $j$, $a_j^\dagger=a_j$, with complex conjugate transpose.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16), p. 8; §2, (27)–(28), p. 10)][mbeng2024quantumIsing] supplies the spin, fermion and
parity conventions. This finite-matrix identity is derived here. -/
lemma majoranaX_adjoint {N : ℕ} (j : Fin N) :
    (majoranaX j).conjTranspose = majoranaX j := by
  unfold majoranaX
  rw [pauli_adjoint, dot_site]
  simp [prefixMask]

/-- For $N\in\mathbb N$ let $B_N=(\mathbb Z/2\mathbb Z)^N$ be the computational labels and let all
operators be complex matrices on $B_N$, with identity $I$. For a site $j$,
$X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, with bit addition modulo
two. Put $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$, $b_j=(\prod_{r<j}Z_r)Y_j$ and
$P=\prod_jZ_j$. For $q\in\{0,1\}$ set $P_q=(I+(-1)^qP)/2$, where $q=0$ is even fermion parity
and $q=1$ is odd. Statements with a site label require that site to exist.

For every site $j$, $b_j^\dagger=b_j$, with complex conjugate transpose.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16), p. 8; §2, (27)–(28), p. 10)][mbeng2024quantumIsing] supplies the spin, fermion and
parity conventions. This finite-matrix identity is derived here. -/
lemma majoranaY_adjoint {N : ℕ} (j : Fin N) :
    (majoranaY j).conjTranspose = majoranaY j := by
  unfold majoranaY
  rw [Matrix.conjTranspose_smul, pauli_adjoint, dot_site]
  simp [prefixMask, siteMask, phase, Complex.star_def]

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For each site $j$, the adjoint of $(a_j+ib_j)/2$ equals $(a_j-ib_j)/2$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are
derived here. -/
theorem annihilation_adjoint {N : ℕ} (j : Fin N) :
    (annihilation j).conjTranspose = creation j := by
  unfold annihilation creation
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    majoranaX_adjoint, majoranaY_adjoint]
  simp [Complex.star_def, sub_eq_add_neg]

/-- For $N\in\mathbb N$ let $B_N=(\mathbb Z/2\mathbb Z)^N$ be the computational labels and let all
operators be complex matrices on $B_N$, with identity $I$. For a site $j$,
$X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, with bit addition modulo
two. Put $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$, $b_j=(\prod_{r<j}Z_r)Y_j$ and
$P=\prod_jZ_j$. For $q\in\{0,1\}$ set $P_q=(I+(-1)^qP)/2$, where $q=0$ is even fermion parity
and $q=1$ is odd. Statements with a site label require that site to exist.

For every site $j$, $X_j^\dagger=X_j$, with complex conjugate transpose.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16), p. 8; §2, (27)–(28), p. 10)][mbeng2024quantumIsing] supplies the spin, fermion and
parity conventions. This finite-matrix identity is derived here. -/
lemma spinX_adjoint {N : ℕ} (j : Fin N) : (spinX j).conjTranspose = spinX j := by
  unfold spinX
  rw [pauli_adjoint]
  simp

/-- For $N\in\mathbb N$ let $B_N=(\mathbb Z/2\mathbb Z)^N$ be the computational labels and let all
operators be complex matrices on $B_N$, with identity $I$. For a site $j$,
$X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, with bit addition modulo
two. Put $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$, $b_j=(\prod_{r<j}Z_r)Y_j$ and
$P=\prod_jZ_j$. For $q\in\{0,1\}$ set $P_q=(I+(-1)^qP)/2$, where $q=0$ is even fermion parity
and $q=1$ is odd. Statements with a site label require that site to exist.

For every site $j$, $Z_j^\dagger=Z_j$, with complex conjugate transpose.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16), p. 8; §2, (27)–(28), p. 10)][mbeng2024quantumIsing] supplies the spin, fermion and
parity conventions. This finite-matrix identity is derived here. -/
lemma spinZ_adjoint {N : ℕ} (j : Fin N) : (spinZ j).conjTranspose = spinZ j := by
  unfold spinZ
  rw [pauli_adjoint]
  simp

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For all sites $j,k$, $X_jX_k=X_kX_j$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are
derived here. -/
lemma spinX_commute {N : ℕ} (j k : Fin N) : spinX j * spinX k = spinX k * spinX j := by
  unfold spinX
  rw [pauliXZ_mul, pauliXZ_mul]
  simp [add_comm]

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For every $N\ge0$, $P^\dagger=P$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are
derived here. -/
lemma parity_adjoint (N : ℕ) : (parity N).conjTranspose = parity N := by
  unfold parity
  rw [pauli_adjoint]
  simp

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For each site $j$, $X_j^2=I$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are
derived here. -/
lemma spinX_square {N : ℕ} (j : Fin N) : spinX j * spinX j = 1 := by
  unfold spinX
  rw [pauliXZ_mul]
  simp [mask_add_self, pauli_zero]

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For all sites $j,k$ and bit strings $x,y$, $(X_jX_k)_{y,x}=1$ if $y=x+e_j+e_k$, and $0$
otherwise, including $j=k$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are
derived here. -/
lemma spinXX_apply {N : ℕ} (j k : Fin N) (y x : Basis N) :
    (spinX j * spinX k) y x = if y = x + (siteMask j + siteMask k) then 1 else 0 := by
  unfold spinX
  rw [pauliXZ_mul]
  simp [pauliXZ_apply]

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For all sites $j$ and bit strings $x,y$, $(Z_j)_{y,x}=(-1)^{x_j}$ if $y=x$, and $0$ otherwise.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are
derived here. -/
lemma spinZ_apply {N : ℕ} (j : Fin N) (y x : Basis N) :
    spinZ j y x = if y = x then (-1 : ℂ) ^ (x j).val else 0 := by
  unfold spinZ
  rw [pauliXZ_apply, dotProduct_comm, dot_site]
  simp

/-! ## B. Ising Hamiltonians and parity sectors -/

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define

$$
H_{\rm
open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad H=H_{\rm open}-JX_{N-1}X_0.
$$

The closing
bond includes the one-site self-bond and both bonds of the two-site ring. For $q\in\{0,1\}$,
put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$

Here $q=0$ is even spin
parity and $q=1$ is odd spin parity.

The open-chain Hamiltonian is $H_{\rm open}$.

Source: defined here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing].
The finite matrix formulation and this definition are introduced here. -/
noncomputable def openSpinHamiltonian (n : ℕ) (J h : ℝ) : Operator (n + 1) :=
  -(J : ℂ) • (∑ j : Fin n, spinX j.castSucc * spinX j.succ) -
    (h : ℂ) • (∑ j : Fin (n + 1), spinZ j)

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define

$$
H_{\rm
open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad H=H_{\rm open}-JX_{N-1}X_0.
$$

The closing
bond includes the one-site self-bond and both bonds of the two-site ring. For $q\in\{0,1\}$,
put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$

Here $q=0$ is even spin
parity and $q=1$ is odd spin parity.

The periodic spin Hamiltonian is $H$.

Source: defined here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§2, (23), p. 9)][mbeng2024quantumIsing].
The finite matrix formulation and this definition are introduced here. -/
noncomputable def spinHamiltonian (n : ℕ) (J h : ℝ) : Operator (n + 1) :=
  openSpinHamiltonian n J h - (J : ℂ) • (spinX (Fin.last n) * spinX 0)

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define

$$
H_{\rm
open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad H=H_{\rm open}-JX_{N-1}X_0.
$$

The closing
bond includes the one-site self-bond and both bonds of the two-site ring. For $q\in\{0,1\}$,
put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$

Here $q=0$ is even spin
parity and $q=1$ is odd spin parity.

Define the open Majorana operator $K_{\rm open}=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}$.

Source: defined here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing].
The finite matrix formulation and this definition are introduced here. -/
noncomputable def bulkHamiltonian (n : ℕ) (J h : ℝ) : Operator (n + 1) :=
  Complex.I • ((h : ℂ) • (∑ j : Fin (n + 1), majoranaX j * majoranaY j) +
    (J : ℂ) • (∑ j : Fin n, majoranaY j.castSucc * majoranaX j.succ))

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define

$$
H_{\rm
open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad H=H_{\rm open}-JX_{N-1}X_0.
$$

The closing
bond includes the one-site self-bond and both bonds of the two-site ring. For $q\in\{0,1\}$,
put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$

Here $q=0$ is even spin
parity and $q=1$ is odd spin parity.

Define the fermionic operator $K_{\rm open}-iJPb_{N-1}a_0$, where $K_{\rm
open}=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}$.

Source: defined here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§1, (16)–(20), pp. 8–9; §2, (24)–(27),
p. 10)][mbeng2024quantumIsing].
The finite matrix formulation and this definition are introduced here. -/
noncomputable def fermionHamiltonian (n : ℕ) (J h : ℝ) : Operator (n + 1) :=
  bulkHamiltonian n J h - (Complex.I * (J : ℂ)) •
    (parity (n + 1) * majoranaY (Fin.last n) * majoranaX 0)

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

The spin-parity projection is $P_q$ for $q\in\{0,1\}$, also on the empty spin space.

Source: defined here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§2, (28), p.
10)][mbeng2024quantumIsing].
The finite matrix formulation and this definition are introduced here. -/
noncomputable def parityProjector (N : ℕ) (odd : Bool) : Operator N :=
  (1 / 2 : ℂ) • (1 + (if odd then (-1 : ℂ) else 1) • parity N)

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define

$$
H_{\rm
open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad H=H_{\rm open}-JX_{N-1}X_0.
$$

The closing
bond includes the one-site self-bond and both bonds of the two-site ring. For $q\in\{0,1\}$,
put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$

Here $q=0$ is even spin
parity and $q=1$ is odd spin parity.

The quadratic operator with fixed spin-parity boundary sign is $K_q$.

Source: defined here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§2, (31), p.
11)][mbeng2024quantumIsing].
The finite matrix formulation and this definition are introduced here. -/
noncomputable def sectorHamiltonian (n : ℕ) (J h : ℝ) (odd : Bool) : Operator (n + 1) :=
  bulkHamiltonian n J h +
    (if odd then Complex.I * (J : ℂ) else -(Complex.I * (J : ℂ))) •
      (majoranaY (Fin.last n) * majoranaX 0)

private lemma prefix_successor {n : ℕ} (j : Fin n) :
    prefixMask j.succ = prefixMask j.castSucc + siteMask j.castSucc := by
  have hl : j.castSucc.val = j.val := rfl
  have hr : j.succ.val = j.val + 1 := rfl
  ext k
  by_cases hk : k = j.castSucc
  · subst k
    simp [prefixMask, siteMask]
  · have hv : k.val ≠ j.val := by
      intro h
      exact hk (Fin.ext h)
    by_cases hlt : k < j.castSucc
    · have hlt' : k < j.succ := by omega
      simp [prefixMask, siteMask, hk, hlt, hlt']
    · have hlt' : ¬ k < j.succ := by omega
      simp [prefixMask, siteMask, hk, hlt, hlt']

private lemma prefix_last (n : ℕ) :
    prefixMask (Fin.last n) + siteMask (Fin.last n) = (fun _ => 1 : Basis (n + 1)) := by
  have hl : (Fin.last n).val = n := rfl
  ext k
  by_cases hk : k = Fin.last n
  · subst k
    simp [prefixMask, siteMask]
  · have hv : k.val ≠ n := by
      intro h
      exact hk (Fin.ext h)
    have hlt : k < Fin.last n := by omega
    simp [prefixMask, siteMask, hk, hlt]

private lemma prefix_zero (n : ℕ) : prefixMask (0 : Fin (n + 1)) = 0 := by
  funext k
  simp [prefixMask]

/-- For $N\in\mathbb N$ let $B_N=(\mathbb Z/2\mathbb Z)^N$ be the computational labels and let all
operators be complex matrices on $B_N$, with identity $I$. For a site $j$,
$X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, with bit addition modulo
two. Put $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$, $b_j=(\prod_{r<j}Z_r)Y_j$ and
$P=\prod_jZ_j$. For $q\in\{0,1\}$ set $P_q=(I+(-1)^qP)/2$, where $q=0$ is even fermion parity
and $q=1$ is odd. Statements with a site label require that site to exist.

For every $N\geq0$, $P^2=I$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16), p. 8; §2, (27)–(28), p. 10)][mbeng2024quantumIsing] supplies the spin, fermion and
parity conventions. This finite-matrix identity is derived here. -/
lemma parity_square (N : ℕ) : parity N * parity N = 1 := by
  unfold parity
  rw [pauliXZ_mul]
  simp [mask_add_self, pauli_zero]

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define

$$
H_{\rm
open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad H=H_{\rm open}-JX_{N-1}X_0.
$$

The closing
bond includes the one-site self-bond and both bonds of the two-site ring. For $q\in\{0,1\}$,
put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$

Here $q=0$ is even spin
parity and $q=1$ is odd spin parity.

For every $0\le j<N-1$, $b_ja_{j+1}=iX_jX_{j+1}$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§1, (16)–(17), p.
8)][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are derived
here. -/
theorem neighbor_product {n : ℕ} (j : Fin n) :
    majoranaY j.castSucc * majoranaX j.succ =
      Complex.I • (spinX j.castSucc * spinX j.succ) := by
  have hne : j.succ ≠ j.castSucc := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc] at hv
    omega
  have hnot : ¬ j.succ < j.castSucc := by
    change ¬ j.val + 1 < j.val
    omega
  unfold majoranaY majoranaX spinX
  rw [Matrix.smul_mul, pauliXZ_mul, pauliXZ_mul, dot_site, prefix_successor]
  simp [mask_add_self, prefixMask, siteMask, hne, hnot]

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define

$$
H_{\rm
open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad H=H_{\rm open}-JX_{N-1}X_0.
$$

The closing
bond includes the one-site self-bond and both bonds of the two-site ring. For $q\in\{0,1\}$,
put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$

Here $q=0$ is even spin
parity and $q=1$ is odd spin parity.

For every $N=n+1\ge1$, $b_{N-1}a_0=-iPX_{N-1}X_0$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§1, (18)–(20), pp.
8–9)][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are
derived here. -/
theorem boundary_product (n : ℕ) :
    majoranaY (Fin.last n) * majoranaX (0 : Fin (n + 1)) =
      (-Complex.I) • (parity (n + 1) * spinX (Fin.last n) * spinX 0) := by
  unfold majoranaY majoranaX parity spinX
  rw [Matrix.smul_mul, pauliXZ_mul, dot_site]
  simp only [prefix_last, prefix_zero]
  rw [Matrix.mul_assoc, pauliXZ_mul]
  simp only [zero_dotProduct, ZMod.val_zero, pow_zero, one_smul, add_zero]
  rw [pauliXZ_mul, dotProduct_add, dot_site, dot_site]
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  simp [phase, h2]

private lemma parity_boundary_product (n : ℕ) :
    parity (n + 1) * majoranaY (Fin.last n) * majoranaX (0 : Fin (n + 1)) =
      (-Complex.I) • (spinX (Fin.last n) * spinX 0) := by
  rw [Matrix.mul_assoc, boundary_product, Matrix.mul_smul]
  simp only [← Matrix.mul_assoc, parity_square, Matrix.one_mul]

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define

$$
H_{\rm
open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad H=H_{\rm open}-JX_{N-1}X_0.
$$

The closing
bond includes the one-site self-bond and both bonds of the two-site ring. For $q\in\{0,1\}$,
put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$

Here $q=0$ is even spin
parity and $q=1$ is odd spin parity.

For every $N=n+1\ge1$ and real $J,h$, $ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}=H_{\rm
open}$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§1, (16)–(20), pp. 8–9; §2, (24)–(25),
p. 10)][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are
derived here. -/
theorem bulk_eq_open (n : ℕ) (J h : ℝ) :
    bulkHamiltonian n J h = openSpinHamiltonian n J h := by
  unfold bulkHamiltonian openSpinHamiltonian
  simp_rw [majoranaXY_same, neighbor_product]
  rw [← Finset.smul_sum, ← Finset.smul_sum]
  rw [smul_comm (h : ℂ) Complex.I, smul_comm (J : ℂ) Complex.I,
    ← smul_add, smul_smul, Complex.I_mul_I]
  module

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define

$$
H_{\rm
open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad H=H_{\rm open}-JX_{N-1}X_0.
$$

The closing
bond includes the one-site self-bond and both bonds of the two-site ring. For $q\in\{0,1\}$,
put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$

Here $q=0$ is even spin
parity and $q=1$ is odd spin parity.

For every $N=n+1\ge1$ and real $J,h$,
$H=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-iJPb_{N-1}a_0$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§2, (23)–(27), pp.
9–10)][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are
derived here. -/
theorem spin_hamiltonian_eq (n : ℕ) (J h : ℝ) :
    spinHamiltonian n J h = fermionHamiltonian n J h := by
  unfold spinHamiltonian fermionHamiltonian
  rw [bulk_eq_open, parity_boundary_product, smul_smul]
  have hc : Complex.I * (J : ℂ) * (-Complex.I) = (J : ℂ) := by
    rw [mul_neg, mul_comm Complex.I (J : ℂ), mul_assoc, Complex.I_mul_I,
      mul_neg_one, neg_neg]
  rw [hc]

/-- For $N\in\mathbb N$ let $B_N=(\mathbb Z/2\mathbb Z)^N$ be the computational labels and let all
operators be complex matrices on $B_N$, with identity $I$. For a site $j$,
$X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, with bit addition modulo
two. Put $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$, $b_j=(\prod_{r<j}Z_r)Y_j$ and
$P=\prod_jZ_j$. For $q\in\{0,1\}$ set $P_q=(I+(-1)^qP)/2$, where $q=0$ is even fermion parity
and $q=1$ is odd. Statements with a site label require that site to exist.

For every site $j$, $PZ_j=Z_jP$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16), p. 8; §2, (27)–(28), p. 10)][mbeng2024quantumIsing] supplies the spin, fermion and
parity conventions. This finite-matrix identity is derived here. -/
lemma parity_spinZ {N : ℕ} (j : Fin N) :
    parity N * spinZ j = spinZ j * parity N := by
  unfold parity spinZ
  rw [pauliXZ_mul, pauliXZ_mul]
  simp [add_comm]

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For each site $j$, $PX_j=-X_jP$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are
derived here. -/
lemma parity_spinX {N : ℕ} (j : Fin N) :
    parity N * spinX j = -(spinX j * parity N) := by
  unfold parity spinX
  rw [pauliXZ_mul, pauliXZ_mul, dot_site]
  simp [phase]

private lemma parity_spinXX {N : ℕ} (j k : Fin N) :
    parity N * (spinX j * spinX k) = (spinX j * spinX k) * parity N := by
  rw [← Matrix.mul_assoc, parity_spinX, neg_mul, Matrix.mul_assoc,
    parity_spinX, mul_neg, neg_neg, Matrix.mul_assoc]

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define

$$
H_{\rm
open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad H=H_{\rm open}-JX_{N-1}X_0.
$$

The closing
bond includes the one-site self-bond and both bonds of the two-site ring. For $q\in\{0,1\}$,
put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$

Here $q=0$ is even spin
parity and $q=1$ is odd spin parity.

For every $N=n+1\ge1$ and real $J,h$, $PH=HP$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§2, pp. 9–11)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. -/
theorem parity_hamiltonian (n : ℕ) (J h : ℝ) :
    parity (n + 1) * spinHamiltonian n J h = spinHamiltonian n J h * parity (n + 1) := by
  unfold spinHamiltonian openSpinHamiltonian
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Finset.mul_sum, Finset.sum_mul]
  simp_rw [parity_spinXX, parity_spinZ]

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define

$$
H_{\rm
open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad H=H_{\rm open}-JX_{N-1}X_0.
$$

The closing
bond includes the one-site self-bond and both bonds of the two-site ring. For $q\in\{0,1\}$,
put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$

Here $q=0$ is even spin
parity and $q=1$ is odd spin parity.

For every $N=n+1\ge1$ and real $J,h$, $H^\dagger=H$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§2, (23), p. 9)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. -/
theorem spin_hamiltonian_adjoint (n : ℕ) (J h : ℝ) :
    (spinHamiltonian n J h).conjTranspose = spinHamiltonian n J h := by
  unfold spinHamiltonian openSpinHamiltonian
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, spinX_adjoint, spinZ_adjoint]
  simp_rw [spinX_commute]
  simp [Complex.star_def]

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For every $N\ge0$, $P_0+P_1=I$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are
derived here. -/
lemma parity_projectors_add (N : ℕ) :
    parityProjector N false + parityProjector N true = 1 := by
  simp only [parityProjector, Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul]
  module

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For every $N\ge0$ and $q\in\{0,1\}$, $P_q^2=P_q$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are
derived here. -/
lemma parity_projector_square (N : ℕ) (odd : Bool) :
    parityProjector N odd * parityProjector N odd = parityProjector N odd := by
  cases odd <;>
    simp only [parityProjector, Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul]
  all_goals
    simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, neg_mul, mul_neg,
      Matrix.one_mul, Matrix.mul_one, parity_square]
  all_goals module

/-- For $N\in\mathbb N$ let $B_N=(\mathbb Z/2\mathbb Z)^N$ be the computational labels and let all
operators be complex matrices on $B_N$, with identity $I$. For a site $j$,
$X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, with bit addition modulo
two. Put $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$, $b_j=(\prod_{r<j}Z_r)Y_j$ and
$P=\prod_jZ_j$. For $q\in\{0,1\}$ set $P_q=(I+(-1)^qP)/2$, where $q=0$ is even fermion parity
and $q=1$ is odd. Statements with a site label require that site to exist.

For every $N\geq0$, $P_0P_1=0$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16), p. 8; §2, (27)–(28), p. 10)][mbeng2024quantumIsing] supplies the spin, fermion and
parity conventions. This finite-matrix identity is derived here. -/
lemma parity_projectors_mul (N : ℕ) :
    parityProjector N false * parityProjector N true = 0 := by
  simp only [parityProjector, Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_neg,
    Matrix.one_mul, Matrix.mul_one, parity_square]
  module

/-- For $N\in\mathbb N$ let $B_N=(\mathbb Z/2\mathbb Z)^N$ be the computational labels and let all
operators be complex matrices on $B_N$, with identity $I$. For a site $j$,
$X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, with bit addition modulo
two. Put $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$, $b_j=(\prod_{r<j}Z_r)Y_j$ and
$P=\prod_jZ_j$. For $q\in\{0,1\}$ set $P_q=(I+(-1)^qP)/2$, where $q=0$ is even fermion parity
and $q=1$ is odd. Statements with a site label require that site to exist.

For every $N\geq0$ and $q\in\{0,1\}$, $PP_q=(-1)^qP_q$.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16), p. 8; §2, (27)–(28), p. 10)][mbeng2024quantumIsing] supplies the spin, fermion and
parity conventions. This finite-matrix identity is derived here. -/
lemma parity_projector_eigen (N : ℕ) (odd : Bool) :
    parity N * parityProjector N odd =
      (if odd then (-1 : ℂ) else 1) • parityProjector N odd := by
  cases odd <;>
    simp only [parityProjector, Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul]
  all_goals
    simp only [Matrix.mul_smul, mul_add, mul_neg, Matrix.mul_one, parity_square]
  all_goals module

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$. Here $N\ge0$; statements with a site label require
that label to exist.

For every $N\ge0$ and $q\in\{0,1\}$, $P_q^\dagger=P_q$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024), §1, (16)–(20), pp. 8–9; §2, (23)–(33),
pp. 9–11][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are
derived here. -/
lemma parity_projector_adjoint (N : ℕ) (odd : Bool) :
    (parityProjector N odd).conjTranspose = parityProjector N odd := by
  cases odd <;> simp [parityProjector, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, parity_adjoint]

private lemma parity_boundary_comm (n : ℕ) :
    parity (n + 1) * (majoranaY (Fin.last n) * majoranaX 0) =
      (majoranaY (Fin.last n) * majoranaX 0) * parity (n + 1) := by
  have hc : Commute (parity (n + 1))
      (parity (n + 1) * (spinX (Fin.last n) * spinX 0)) :=
    (Commute.refl (parity (n + 1))).mul_right (parity_spinXX (Fin.last n) 0)
  have he : parity (n + 1) * (parity (n + 1) * (spinX (Fin.last n) * spinX 0)) =
      (parity (n + 1) * (spinX (Fin.last n) * spinX 0)) * parity (n + 1) := hc
  rw [boundary_product, Matrix.mul_smul, Matrix.smul_mul]
  simpa only [Matrix.mul_assoc] using congrArg (fun M => (-Complex.I) • M) he

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define

$$
H_{\rm
open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad H=H_{\rm open}-JX_{N-1}X_0.
$$

The closing
bond includes the one-site self-bond and both bonds of the two-site ring. For $q\in\{0,1\}$,
put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$

Here $q=0$ is even spin
parity and $q=1$ is odd spin parity.

For every $N=n+1\ge1$, real $J,h$ and $q\in\{0,1\}$, $HP_q=K_qP_q$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§2, (28)–(33), pp.
10–11)][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are
derived here. -/
theorem sector_boundary (n : ℕ) (J h : ℝ) (odd : Bool) :
    spinHamiltonian n J h * parityProjector (n + 1) odd =
      sectorHamiltonian n J h odd * parityProjector (n + 1) odd := by
  have hb : (parity (n + 1) * majoranaY (Fin.last n) * majoranaX 0) *
      parityProjector (n + 1) odd = (if odd then (-1 : ℂ) else 1) •
        ((majoranaY (Fin.last n) * majoranaX 0) * parityProjector (n + 1) odd) := by
    rw [Matrix.mul_assoc (parity (n + 1)) (majoranaY (Fin.last n)) (majoranaX 0),
      parity_boundary_comm, Matrix.mul_assoc, parity_projector_eigen, Matrix.mul_smul]
  rw [spin_hamiltonian_eq]
  unfold fermionHamiltonian sectorHamiltonian
  simp only [sub_mul, add_mul, Matrix.smul_mul]
  rw [hb]
  cases odd <;> simp [sub_eq_add_neg, neg_smul, smul_neg]

/-- For $N\in\mathbb N$ let $B_N=(\mathbb Z/2\mathbb Z)^N$ be the computational labels and let all
operators be complex matrices on $B_N$, with identity $I$. For a site $j$,
$X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, with bit addition modulo
two. Put $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$, $b_j=(\prod_{r<j}Z_r)Y_j$ and
$P=\prod_jZ_j$. For $q\in\{0,1\}$ set $P_q=(I+(-1)^qP)/2$, where $q=0$ is even fermion parity
and $q=1$ is odd. Statements with a site label require that site to exist.

For every $N=n+1\geq1$, real $J,h$ and $q\in\{0,1\}$, define
$H=-J\sum_{j=0}^{N-2}X_jX_{j+1}-JX_{N-1}X_0-h\sum_{j=0}^{N-1}Z_j$. Then $HP_q=P_qH$, including
the one-site self-bond and both directed bonds of the two-site ring.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16), p. 8; §2, (27)–(28), p. 10)][mbeng2024quantumIsing] supplies the spin, fermion and
parity conventions. This finite-matrix identity is derived here. -/
lemma hamiltonian_projector_commute (n : ℕ) (J h : ℝ) (odd : Bool) :
    spinHamiltonian n J h * parityProjector (n + 1) odd =
      parityProjector (n + 1) odd * spinHamiltonian n J h := by
  cases odd <;>
    simp only [parityProjector, Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul]
  all_goals
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_neg, neg_mul,
      Matrix.mul_one, Matrix.one_mul]
  all_goals rw [parity_hamiltonian]

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define

$$
H_{\rm
open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad H=H_{\rm open}-JX_{N-1}X_0.
$$

The closing
bond includes the one-site self-bond and both bonds of the two-site ring. For $q\in\{0,1\}$,
put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$

Here $q=0$ is even spin
parity and $q=1$ is odd spin parity.

For every $N=n+1\ge1$, real $J,h$ and $q\in\{0,1\}$, $P_qHP_q=P_qK_qP_q$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§2, (28)–(33), pp.
10–11)][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are
derived here. -/
theorem sector_sandwich (n : ℕ) (J h : ℝ) (odd : Bool) :
    parityProjector (n + 1) odd * spinHamiltonian n J h * parityProjector (n + 1) odd =
      parityProjector (n + 1) odd * sectorHamiltonian n J h odd *
        parityProjector (n + 1) odd := by
  simpa only [Matrix.mul_assoc] using
    congrArg (fun M => parityProjector (n + 1) odd * M) (sector_boundary n J h odd)

/-- For $N\in\mathbb N$, put $B_N=(\mathbb Z/2\mathbb Z)^N$ and $\mathcal H_N=\mathbb C^{B_N}$. Use
the computational basis $|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity. The Pauli
operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and $Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where
addition of bits is modulo two. Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$. Sites have labels $0\le j<N$,
and all operators are $2^N\times2^N$ complex matrices. The symbol $\delta_{jk}$ is $1$ if $j=k$
and $0$ otherwise.

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define

$$
H_{\rm
open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad H=H_{\rm open}-JX_{N-1}X_0.
$$

The closing
bond includes the one-site self-bond and both bonds of the two-site ring. For $q\in\{0,1\}$,
put $P_q=(I+(-1)^qP)/2$ and


$$
K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.
$$

Here $q=0$ is even spin
parity and $q=1$ is odd spin parity.

For every $N=n+1\ge1$ and real $J,h$, $H=P_0K_0P_0+P_1K_1P_1$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024) (§2, (29)–(33), pp.
10–11)][mbeng2024quantumIsing]. The finite matrix formulation and the displayed result are
derived here. -/
theorem parity_block_decomposition (n : ℕ) (J h : ℝ) :
    spinHamiltonian n J h =
      parityProjector (n + 1) false * sectorHamiltonian n J h false *
        parityProjector (n + 1) false +
      parityProjector (n + 1) true * sectorHamiltonian n J h true *
        parityProjector (n + 1) true := by
  rw [← sector_sandwich, ← sector_sandwich,
    ← hamiltonian_projector_commute n J h false,
    ← hamiltonian_projector_commute n J h true]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, parity_projector_square,
    parity_projector_square, ← mul_add, parity_projectors_add, Matrix.mul_one]

end PhyslibExt.CondensedMatter.QuantumIsingJordanWigner

end
