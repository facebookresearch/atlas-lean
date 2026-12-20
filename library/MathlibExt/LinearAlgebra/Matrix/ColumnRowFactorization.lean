/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Column–row factorization of a matrix

A matrix of rank $c$ is the product of a matrix with $c$ columns and a matrix with $c$ rows.
-/

@[expose] public section

namespace Matrix

/-- **Column–row factorization.** Let $K$ be a field, let $m$ be a set and $n$ a finite set, and
let $A$ be an $m \times n$ matrix over $K$ whose rank, the dimension of the span of its columns
in $K^m$, is $c$. Then there are an $m \times c$ matrix $C$ and a $c \times n$ matrix $R$ over $K$
with $A = CR$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, 3.56, p. 78, proves this
for $m \times n$ matrices with entries in $\mathbf{R}$ or $\mathbf{C}$, with $m$ and $n$ finite, and
column rank $c \ge 1$. The extension to any field $K$, to any set $m$ of rows, and to $c = 0$ is
derived here.
-/
theorem exists_eq_mul_of_rank {K m n : Type*} [Field K] [Fintype n]
    (A : Matrix m n K) :
    ∃ (C : Matrix m (Fin A.rank) K) (R : Matrix (Fin A.rank) n K), A = C * R := by
  let S := Submodule.span K (Set.range Aᵀ)
  have : FiniteDimensional K S := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have hS : Module.finrank K S = A.rank := (rank_eq_finrank_span_cols A).symm
  let b : Module.Basis (Fin A.rank) K S := Module.finBasisOfFinrankEq K S hS
  let col : n → S := fun j => ⟨Aᵀ j, Submodule.subset_span ⟨j, rfl⟩⟩
  refine ⟨Matrix.of fun i k => (b k : m → K) i, Matrix.of fun k j => b.repr (col j) k, ?_⟩
  ext i j
  have h := congrArg (fun x : S => (x : m → K) i) (b.sum_repr (col j))
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, col, transpose_apply] at h
  rw [Matrix.mul_apply, ← h]
  exact Finset.sum_congr rfl fun k _ => by simp [col, mul_comm]

end Matrix
