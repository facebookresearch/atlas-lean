/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-! # Coefficients of a one-variable permanent projection -/

@[expose] public section
namespace PermProjection
open Polynomial

/-- **Project matrix entries to zero, one or a common indeterminate.**
Entry `(i, j)` is `0` when `live i j` is false. Otherwise it is `X` when `mark i j` is true and
`1` when it is false. So each entry is `0`, `1` or `X`, as in a projection in the sense of the
cited Definition 14.6 with one variable.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.A, Definition 8.29, p. 167 and §14.1, Definition 14.6, p. 258,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The substitution is a one-variable
instance of the source's algebraic projections. -/
noncomputable def table {I : Type*} (live mark : I → I → Bool) : Matrix I I (Polynomial Nat) :=
  fun i j => if live i j then X^(mark i j).toNat else 0

/-- **The coefficient counts surviving matchings of the specified marked size.**
For a finite index type, the coefficient of `X ^ k` in the permanent of `table live mark` equals
the number of permutations `σ` such that every position `(σ j, j)` is live and exactly `k` of
these positions are marked.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.A, Definition 8.29, p. 167 and §14.1, Definition 14.6, p. 258,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The permanent definition and the
projection definition are used here. The exact coefficient count after identifying variables
is proved in this formalization. -/
theorem histogram {I : Type*} [Fintype I] [DecidableEq I] (live mark : I → I → Bool) (k : Nat) :
    ((table live mark).permanent).coeff k = (Finset.univ.filter fun σ : Equiv.Perm I =>
      (∀ j, live (σ j) j = true) ∧ (∑ j, (mark (σ j) j).toNat) = k).card := by
  classical
  have term (σ : Equiv.Perm I) : (∏ j, table live mark (σ j) j) =
      if ∀ j, live (σ j) j = true then X^(∑ j, (mark (σ j) j).toNat) else 0 := by
    split
    next ok => simp only [table,ok,↓reduceIte]; rw [Finset.prod_pow_eq_pow_sum]
    next bad =>
      push Not at bad; obtain ⟨j,hj⟩ := bad
      apply Finset.prod_eq_zero (Finset.mem_univ j); simp [table,hj]
  rw [Matrix.permanent,Polynomial.finsetSum_coeff]; simp_rw [term]
  rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro σ _
  split <;> rename_i h
  · by_cases e : (∑ j, (mark (σ j) j).toNat) = k <;> simp [h,Polynomial.coeff_X_pow,e,Ne.symm]
  · simp [h]

end PermProjection
