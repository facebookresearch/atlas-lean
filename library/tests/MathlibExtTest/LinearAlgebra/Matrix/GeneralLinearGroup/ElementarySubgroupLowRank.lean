/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.ElementarySubgroupLowRank

/-!
# The elementary subgroup in ranks zero, one, and two
-/

namespace Matrix.GeneralLinearGroup

private theorem finZero : elementarySubgroup (Fin 0) ℤ = ⊥ :=
  elementarySubgroup_eq_bot_of_subsingleton (Fin 0) ℤ

private theorem finOne : elementarySubgroup (Fin 1) ℤ = ⊥ :=
  (elementarySubgroup_eq_bot_iff (Fin 1) ℤ).2 inferInstance

private theorem finTwo :
    ∃ g ∈ elementarySubgroup (Fin 2) ℤ,
      (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1 ∧ g ≠ 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨elementary 0 1 h01 1, elementary_mem_elementarySubgroup 0 1 h01 1, ?_, ?_⟩
  · simp [Matrix.one_apply_ne h01]
  · intro h
    have hentry := congrArg (fun g : GL (Fin 2) ℤ => (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h
    simp [Matrix.one_apply_ne h01] at hentry

end Matrix.GeneralLinearGroup
