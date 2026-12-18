/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Multiplicities on the diagonal of a triangular matrix

An upper triangular matrix records the dimensions of the generalized eigenspaces of its operator
on its diagonal, including repeated occurrences of the same scalar.
-/

@[expose] public section

namespace LinearMap

open Module Polynomial

/-- **Dimension of a generalized eigenspace from a triangular matrix.** Let $T$ be an endomorphism
of a vector space $V$ over a field $K$. Suppose its matrix $A$ in a basis indexed by a finite
linearly ordered set $I$ is upper triangular. For any $\mu\in K$, let $G_\mu$ be the subspace of
vectors killed by some positive power of $T-\mu\,\mathrm{id}_V$. Then $\dim_K G_\mu$ is the number
of indices $i\in I$ for which $A_{ii}=\mu$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, 8.31, p. 313; multiplicity
as in 8.23, p. 310 (https://linear.axler.net/LADR4e.pdf). The chapter assumes a nonzero,
finite-dimensional space on p. 297; 8.31 assumes complex scalars and treats eigenvalues. The
extensions to arbitrary fields, the zero space and scalars that are not eigenvalues are derived
here. -/
theorem finrank_maxGenEigenspace_eq_card_diagonal {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Fintype ι] [LinearOrder ι] (T : End K V) (b : Basis ι K V)
    (h : (toMatrix b b T).IsUpperTriangular) (μ : K) :
    finrank K (T.maxGenEigenspace μ) = Nat.card {i : ι // μ = toMatrix b b T i i} := by
  classical
  let _ : FiniteDimensional K V := Module.Finite.of_basis b
  let d : ι → K := fun i ↦ toMatrix b b T i i
  have hroots : T.charpoly.roots = Finset.univ.val.map d := by
    rw [← T.charpoly_toMatrix b, Matrix.charpoly_of_isUpperTriangular _ h]
    simpa only [Finset.prod, Multiset.map_map, Function.comp_def, d] using
      roots_multiset_prod_X_sub_C (Finset.univ.val.map d)
  rw [finrank_maxGenEigenspace_eq, ← count_roots, hroots, Multiset.count_map,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

end LinearMap
