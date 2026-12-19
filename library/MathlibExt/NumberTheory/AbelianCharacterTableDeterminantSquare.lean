/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Squared determinant of a finite abelian character table

## References
* P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
  Chapter 5, §4, equation (26), p. 75.
-/

namespace MetaMathlibExt
open Matrix

/-- **The squared character-table determinant records the sign of inversion.**
Let $G$ be a finite abelian group of order $n$, written additively, and enumerate its
complex characters by $G$. In the table $M$ the row indexed by $i$ evaluates its character
at every group element. If $r_2$ counts the unordered pairs $\{g,-g\}$ with $g\ne-g$,
then $\det(M)^2=(-1)^{r_2}n^n$, independently of the chosen enumeration.

Source: P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
Chapter 5, §4, equation (26), p. 75. -/
public theorem abelian_character_table_determinant_square (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] (e : G ≃ AddChar G ℂ) :
    let M : Matrix G G ℂ := Matrix.of fun i j ↦ e i j
    let n := Fintype.card G
    M.det ^ 2 = (-1 : ℂ) ^ ((n - Nat.card {g : G // -g = g}) / 2) * (n : ℂ)^n := by
  classical
  let M : Matrix G G ℂ := Matrix.of fun i j ↦ e i j
  let σ := Equiv.neg G
  have gram : M.transpose * M = (((Fintype.card G : ℂ) • (1 : Matrix G G ℂ)).submatrix σ id) := by
    ext x y; rw [Matrix.mul_apply]
    change (∑ i, e i x * e i y) = _; simp_rw [← AddChar.map_add_eq_mul]
    rw [e.sum_comp (fun ψ : AddChar G ℂ ↦ ψ (x+y)), AddChar.sum_apply_eq_ite]
    change _ = (Fintype.card G : ℂ) * (1 : Matrix G G ℂ) (-x) y
    rw [Matrix.one_apply]; by_cases h : -x=y
    · subst y; simp
    · have hn : x+y≠0 := fun H ↦ h (neg_eq_of_add_eq_zero_right H)
      simp [h,hn]
  have hs : σ ^ 2 = 1 := by ext x; exact neg_neg x
  have negSign := Equiv.Perm.sign_of_pow_two_eq_one hs
  have fixed : Fintype.card (Function.fixedPoints σ) = Nat.card {g : G // -g = g} :=
    Nat.card_eq_fintype_card.symm
  rw [fixed] at negSign
  have H := congrArg Matrix.det gram
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_permute,negSign,Matrix.det_smul,
    Matrix.det_one,mul_one] at H
  change M.det ^ 2 = _; rw [sq]; simpa using H

end MetaMathlibExt
