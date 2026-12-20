/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.LaplacianAlgebraMaximal

open MathlibExt.Algebra.LaplacianAlgebraMaximalAMR67Problem0023Wanted
open MvPolynomial

-- There is a single point in dimension zero. The bottom algebra already contains
-- both empty sums, and maximality recovers every polynomial.
example (p : MvPolynomial (Fin 0) ℝ) : p ∈ (⊥ : Subalgebra ℝ (MvPolynomial (Fin 0) ℝ)) := by
  apply laplacianAlgebrasMaximal_holds 0 ⊥ _ p
  · intro x y _
    rw [Subsingleton.elim x y]
  · simp [IsLaplacianAlgebra, radiusSq, laplacian]

-- The convention is the full Laplacian, not half the Laplacian.
example : laplacian (radiusSq 1) = 2 := by
  simp [laplacian, radiusSq]
  rw [← one_add_one_eq_two, map_add, pderiv_one, add_zero]
