/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.AdjoinRoot

/-!
# A polynomial of degree `n` has a splitting field of degree at most `n!`

For a field `K` and `f : K[X]` of degree `n`, Mathlib's splitting field `f.SplittingField` (an
instance of `Polynomial.IsSplittingField K f.SplittingField f`) has degree at most `n!` over `K`.

Mathlib builds the splitting field by adjoining a root of an irreducible factor of `f` and
recursing on the remaining factor of degree `n - 1` (`Polynomial.SplittingFieldAux`). The first
step has degree at most `n` and, by induction, the rest has degree at most `(n - 1)!`; the tower
law multiplies the two bounds.

## Main results

* `Polynomial.finrank_splittingField_le_factorial`

## References

* J. S. Milne, *Fields and Galois Theory*, version 5.10 (2022), Chapter 2, Proposition 2.7, p. 29,
  https://www.jmilne.org/math/CourseNotes/FT.pdf.
-/

@[expose] public section

open Module

namespace Polynomial

universe u

private theorem finrank_splittingFieldAux_le_factorial :
    ∀ (n : ℕ) {K : Type u} [Field K] (f : K[X]), f.natDegree = n →
      finrank K (SplittingFieldAux n f) ≤ n.factorial := by
  intro n
  induction n with
  | zero =>
    intro K _ f _
    change finrank K K ≤ 1
    rw [finrank_self]
  | succ n ih =>
    intro K _ f hf
    have := fact_irreducible_factor f
    change finrank K (SplittingFieldAux n f.removeFactor) ≤ (n + 1).factorial
    have hf0 : f ≠ 0 := by
      rintro rfl
      simp at hf
    have hfac : finrank K (AdjoinRoot f.factor) ≤ n + 1 := by
      rw [(AdjoinRoot.powerBasis (irreducible_factor f).ne_zero).finrank,
        AdjoinRoot.powerBasis_dim, ← hf]
      exact natDegree_le_of_dvd (factor_dvd_of_natDegree_ne_zero (by omega)) hf0
    have hrest := ih f.removeFactor (natDegree_removeFactor' hf)
    rw [← finrank_mul_finrank K (AdjoinRoot f.factor), Nat.factorial_succ]
    exact Nat.mul_le_mul hfac hrest

/-- **A polynomial of degree `n` has a splitting field of degree at most `n!`.** For a field `K`
and `f : K[X]`, the splitting field `f.SplittingField` of `f` over `K` has degree at most
`(f.natDegree)!` over `K`.

Source: J. S. Milne, *Fields and Galois Theory*, version 5.10 (2022), Chapter 2, Proposition 2.7,
p. 29, https://www.jmilne.org/math/CourseNotes/FT.pdf; the proof is derived here from Mathlib's
construction of the splitting field. -/
theorem finrank_splittingField_le_factorial {K : Type u} [Field K] (f : K[X]) :
    finrank K f.SplittingField ≤ f.natDegree.factorial := by
  rw [(SplittingField.algEquivSplittingFieldAux f).toLinearEquiv.finrank_eq]
  exact finrank_splittingFieldAux_le_factorial _ f rfl

end Polynomial
