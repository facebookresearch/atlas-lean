/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import MathlibExt.Data.Fin.Tuple.StableSort
public import MathlibExt.LinearAlgebra.Matrix.KhatriRaoKruskalRank

/-!
# Row-wise tensor products of matrices

All factors share the row index. A column chooses one column from each factor.
For two factors the first column index varies more slowly in lexicographic order.
-/

@[expose] public section

namespace Matrix

open scoped Kronecker

variable {I J R : Type*} [CommMonoid R]

/-- The row-wise tensor product of matrices $A_j$ over a commutative monoid, indexed by a
finite set $J$, has the same row set $I$ and column set $\prod_{j\in J} C_j$, where
$C_j$ indexes the columns of $A_j$. Its entry at row $i$ and tuple $u$ is
$\prod_{j\in J} A_j(i,u_j)$. For an empty family the unique column consists of ones.

For real matrices with positive dimensions $n$ by $a_j$ and $q$ positive, use
$J=\mathrm{Fin}(q)$, $I=\mathrm{Fin}(n)$ and $C_j=\mathrm{Fin}(a_j)$, with index
$t$ representing position $t+1$. The generalization to commutative monoids is made here.

Source: [E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent
structure models with many observed variables* (§8, definition before Lemma 12 and the
iterated product in Lemma 13 (arXiv pp. 22–23))][allman2009identifiability] (not read; unverified).
-/
def rowTensorProduct [Fintype J] {C : J → Type*} (A : (j : J) → Matrix I (C j) R) :
    Matrix I ((j : J) → C j) R :=
  of fun i u ↦ ∏ j, A j i (u j)

/-- In the row-wise tensor product of a finite family over a commutative monoid,
the tuple $u$ picks one entry in row $i$ of each factor to multiply. -/
@[simp]
theorem rowTensorProduct_apply [Fintype J] {C : J → Type*} (A : (j : J) → Matrix I (C j) R)
    (i : I) (u : (j : J) → C j) :
    rowTensorProduct A i u = ∏ j, A j i (u j) := rfl

/-- For a single factor over a commutative monoid, identifying each column tuple with
its only coordinate gives the original matrix. -/
theorem rowTensorProduct_unique [Fintype J] [Unique J] {C : J → Type*}
    (A : (j : J) → Matrix I (C j) R) :
    (rowTensorProduct A).submatrix id (Equiv.piUnique C).symm = A default := by
  ext i u
  rw [submatrix_apply, rowTensorProduct_apply, Fintype.prod_unique]
  exact congrArg (A default i) ((Equiv.piUnique C).apply_symm_apply u)

/-- For two matrices over a commutative monoid, the row-wise tensor product takes
row $(i,i)$ of the Kronecker product for row $i$, with column tuples read as pairs. -/
theorem rowTensorProduct_fin_two_eq_kronecker {C : Fin 2 → Type*}
    (A : (j : Fin 2) → Matrix I (C j) R) :
    rowTensorProduct A = (A 0 ⊗ₖ A 1).submatrix (fun i ↦ (i, i)) (piFinTwoEquiv C) := by
  ext i u
  exact Fin.prod_univ_two (fun j ↦ A j i (u j))

/-- For two matrices over a commutative monoid, the row-wise tensor product with column
tuples read as pairs is the transpose of the Khatri–Rao product of the transposes. -/
theorem rowTensorProduct_fin_two_eq_khatriRao {C : Fin 2 → Type*}
    (A : (j : Fin 2) → Matrix I (C j) R) :
    rowTensorProduct A =
      ((A 0)ᵀ.khatriRao (A 1)ᵀ)ᵀ.submatrix id (piFinTwoEquiv C) :=
  rowTensorProduct_fin_two_eq_kronecker A

/-- For two matrices over a commutative monoid with finite column counts $a_1,a_2$,
flattening the column pairs preserves and reflects lexicographic order. The one-based
column of $(u_1,u_2)$ is $a_2(u_1-1)+u_2$, and the reindexed entry in row $i$ there
is $A_1(i,u_1)A_2(i,u_2)$. If either count is zero there are no column pairs. -/
theorem rowTensorProduct_fin_two_lex {a : Fin 2 → ℕ}
    (A : (j : Fin 2) → Matrix I (Fin (a j)) R) (i : I) (u : (j : Fin 2) → Fin (a j)) :
    let e := (piFinTwoEquiv fun j ↦ Fin (a j)).trans finProdFinEquiv
    (∀ v, e u < e v ↔ toLex (u 0, u 1) < toLex (v 0, v 1)) ∧
    (e u).val + 1 = a 1 * (u 0).val + ((u 1).val + 1) ∧
    (rowTensorProduct A).submatrix id e.symm i (e u) = A 0 i (u 0) * A 1 i (u 1) := by
  intro e
  refine ⟨fun v ↦ ?_, ?_, ?_⟩
  · exact (Tuple.strictMono_finProdFinEquiv (a 0) (a 1)).lt_iff_lt
      (a := toLex (u 0, u 1)) (b := toLex (v 0, v 1))
  · change (finProdFinEquiv (u 0, u 1)).val + 1 = _
    rw [finProdFinEquiv_apply_val, Nat.add_comm (u 1).val, Nat.add_assoc]
  · rw [submatrix_apply, Equiv.symm_apply_apply, rowTensorProduct_fin_two_eq_kronecker]
    rfl

end Matrix
