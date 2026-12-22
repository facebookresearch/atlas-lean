/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.NonClosedMaximalSubgroupSL

/-!
# Testing the rational case of Kourovka 2.54

For every proposed system of defining equations, there is a matrix on which membership in the
maximal subgroup differs from simultaneous vanishing.
-/

open MathlibExt.GroupTheory.NonClosedMaximalSubgroupSLKourovka2Problem54Wanted

example : ∃ n : ℕ, 2 ≤ n ∧ ∃ M : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℚ),
    IsCoatom M ∧ ∀ P : Set (MvPolynomial (Fin n × Fin n) ℚ),
      ∃ A : Matrix.SpecialLinearGroup (Fin n) ℚ,
        ¬ (A ∈ M ↔ ∀ f ∈ P, MvPolynomial.eval (fun ij => A.val ij.1 ij.2) f = 0) := by
  obtain ⟨n, hn, M, hm, hnc⟩ := rationalSLHasNonClosedMaximalSubgroup_holds
  refine ⟨n, hn, M, hm, fun P => ?_⟩
  by_contra! h
  exact hnc ⟨P, Set.ext h⟩
