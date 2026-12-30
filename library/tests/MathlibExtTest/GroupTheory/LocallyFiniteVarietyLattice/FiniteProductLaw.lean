/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.FiniteProductLaw

/-! The common laws themselves define a locally finite variety. -/

open MathlibExt.GroupTheory.LocallyFiniteVarietyLattice
open MathlibExt.GroupTheory.GroupVarietyShared (IsLocallyFiniteVariety)

example :
    IsLocallyFiniteVariety
      (⨅ (n : ℕ) (ρ : Word →* TestGroup n), ρ.ker) := by
  apply locally_finite_of_common
  intro w hw
  exact Subgroup.mem_iInf.mpr fun n => Subgroup.mem_iInf.mpr fun ρ => hw n ρ
