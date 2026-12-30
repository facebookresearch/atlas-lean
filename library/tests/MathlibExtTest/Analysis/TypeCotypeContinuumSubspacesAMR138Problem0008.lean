/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008

open MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008Wanted

example (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (ε : ℝ) (h : 0 < ε) (h' : ε < 1)
    (hx : ¬ HasType X (2 - ε) ∨ ¬ HasCotype X (2 + ε)) :
    ∃ (ι : Type) (Y : ι → Submodule ℝ X), Cardinal.mk ι = Cardinal.continuum ∧
      (∀ i, IsClosed (Y i : Set X)) ∧ ∀ i j, i ≠ j → IsEmpty (Y i ≃L[ℝ] Y j) :=
  continuumManyNonIsomorphicSubspaces_holds X ⟨ε, h, h', hx⟩

example (x : Fin 0 → ℝ) : rademacherAverage x = 0 := by
  simp [rademacherAverage]

-- The first absolute moment is one here, whereas the root mean square is `√2`.
example : rademacherAverage (fun _ : Fin 2 => (1 : ℝ)) = 1 := by
  unfold rademacherAverage
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  norm_num [Fintype.sum_bool, Fin.sum_univ_two, finTwoArrowEquiv, Real.norm_eq_abs]

#print axioms continuumManyNonIsomorphicSubspaces_holds
