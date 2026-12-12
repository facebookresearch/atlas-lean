/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Eigenspace.NonzeroEigenspaceRank

open Module

namespace MathlibExtTest.LinearAlgebra.Eigenspace.NonzeroEigenspaceRank

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

-- Each nonzero eigenvalue's entire eigenspace fits in the rank bound.
example (T : End K V) (a : T.Eigenvalues) (ha : (a : K) ≠ 0) :
    finrank K (T.eigenspace a) ≤ finrank K T.range := by
  classical
  let i : {μ : T.Eigenvalues // (μ : K) ≠ 0} := ⟨a, ha⟩
  refine le_trans ?_ T.sum_finrank_eigenspace_le_finrank_range
  exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (finrank K (T.eigenspace (j.val : K))))
    (Finset.mem_univ i)

-- For the zero operator the zero eigenspace contributes nothing to the sum.
open Classical in
example : (∑ a : {μ : (0 : End K V).Eigenvalues // (μ : K) ≠ 0},
    finrank K ((0 : End K V).eigenspace (a.val : K))) = 0 := by
  apply Nat.eq_zero_of_le_zero
  calc
    _ ≤ finrank K (LinearMap.range (0 : End K V)) :=
      (0 : End K V).sum_finrank_eigenspace_le_finrank_range
    _ = 0 := Submodule.finrank_eq_zero.mpr (LinearMap.range_zero (R := K))

end MathlibExtTest.LinearAlgebra.Eigenspace.NonzeroEigenspaceRank
