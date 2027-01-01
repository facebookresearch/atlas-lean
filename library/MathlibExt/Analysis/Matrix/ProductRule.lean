/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Derivatives of matrix products

A matrix-valued function of one variable over a nontrivially normed field is differentiated entry by
entry (`hasDerivAt_matrix`), and the products of two matrix functions, and of a matrix function with
a vector function, satisfy the product rule (`HasDerivAt.matrix_mul`, `HasDerivAt.matrix_mulVec`).
Matrices carry the entrywise topology, so no matrix norm is chosen.
-/

public section

open Matrix

variable {𝕜 l m n : Type*} [NontriviallyNormedField 𝕜] {t : 𝕜}

/-- Let $K$ be a nontrivially normed field, $E$ a normed space over $K$, and $m$, $n$ index sets,
$n$ finite. A function $M$ from $K$ to the $m \times n$ matrices over $E$, with the entrywise
topology, has derivative $M'$ at $t$ if and only if every entry $M_{ij}$ has derivative $M'_{ij}$ at
$t$. -/
theorem hasDerivAt_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Finite n]
    {M : 𝕜 → Matrix m n E} {M' : Matrix m n E} :
    HasDerivAt M M' t ↔ ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t := by
  have := Fintype.ofFinite n
  exact hasDerivAt_pi.trans (forall_congr' fun _ ↦ hasDerivAt_pi)

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]

/-- **Product rule for matrices.** Let $\mathbb{A}$ be a normed algebra over a nontrivially normed
field $K$, and let $l$, $m$, $n$ be index sets with $m$ and $n$ finite. If the functions $M$ and $N$
from $K$ to the $l \times m$ and the $m \times n$ matrices over $\mathbb{A}$ have derivatives $M'$
and $N'$ at $t$, then the matrix product $M N$ has derivative $M' N(t) + M(t) N'$ at $t$. -/
theorem HasDerivAt.matrix_mul [Fintype m] [Finite n] {M : 𝕜 → Matrix l m 𝔸}
    {N : 𝕜 → Matrix m n 𝔸} {M' : Matrix l m 𝔸} {N' : Matrix m n 𝔸} (hM : HasDerivAt M M' t)
    (hN : HasDerivAt N N' t) :
    HasDerivAt (fun s ↦ M s * N s) (M' * N t + M t * N') t := by
  rw [hasDerivAt_matrix] at hM hN ⊢
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact .fun_sum fun k _ ↦ (hM i k).fun_mul (hN k j)

/-- **Product rule for a matrix and a vector.** Let $\mathbb{A}$ be a normed algebra over a
nontrivially normed field $K$, and let $m$, $n$ be index sets with $n$ finite. If the functions $M$
from $K$ to the $m \times n$ matrices over $\mathbb{A}$ and $v$ from $K$ to $\mathbb{A}^n$ have
derivatives $M'$ and $v'$ at $t$, then $M v$ has derivative $M' v(t) + M(t) v'$ at $t$. -/
theorem HasDerivAt.matrix_mulVec [Fintype n] {M : 𝕜 → Matrix m n 𝔸} {v : 𝕜 → n → 𝔸}
    {M' : Matrix m n 𝔸} {v' : n → 𝔸} (hM : HasDerivAt M M' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ M s *ᵥ v s) (M' *ᵥ v t + M t *ᵥ v') t := by
  rw [hasDerivAt_matrix] at hM
  rw [hasDerivAt_pi] at hv ⊢
  intro i
  simp only [mulVec, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib]
  exact .fun_sum fun k _ ↦ (hM i k).fun_mul (hv k)
