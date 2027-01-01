/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Notation.Support
public import Mathlib.Data.Matrix.Mul

/-!
# Restricting a matrix product to the support of its vector
-/

@[expose] public section

namespace Matrix

/-- Let `S` be a matrix over a not necessarily unital or associative semiring, with finitely
many columns. If a set `A` of columns contains the support of a vector `v`, multiplying the
submatrix on those columns by the restriction of `v` gives the original product on every
selected row. The row map `rows` need not be injective.

Sources: Derived here from `Fintype.sum_of_injective`. The real-matrix case with all rows is
used by N. Vlassis, M. P. Pacheco and T. Sauter, *Fast reconstruction of compact context-specific
metabolic network models*, PLoS Computational Biology 10 (2014), proof of Theorem 1,
https://doi.org/10.1371/journal.pcbi.1003424. -/
theorem submatrix_mulVec_of_support_subset {M M' R K : Type*} [NonUnitalNonAssocSemiring K]
    [Fintype R] (S : Matrix M R K) (rows : M' → M) {A : Set R} [Fintype A] {v : R → K}
    (hv : Function.support v ⊆ A) :
    (S.submatrix rows (Subtype.val : A → R)).mulVec (v ∘ Subtype.val) = S.mulVec v ∘ rows := by
  funext i
  change (∑ j : A, S (rows i) j * v j) = ∑ j : R, S (rows i) j * v j
  refine Fintype.sum_of_injective (Subtype.val : A → R) Subtype.val_injective
    (fun j : A => S (rows i) j * v j) (fun j : R => S (rows i) j * v j) ?_ (fun _ => rfl)
  intro j hj
  have hjA : j ∉ A := fun h => hj ⟨⟨j, h⟩, rfl⟩
  rw [Function.support_subset_iff'.mp hv j hjA, mul_zero]

end Matrix
