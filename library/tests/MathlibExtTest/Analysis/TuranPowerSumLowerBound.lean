/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.TuranPowerSumLowerBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.TuranPowerSumLowerBoundErdosProblem519Wanted

example : powerSumMaxBoundedBelow := powerSumMaxBoundedBelow_holds

-- The first sum can vanish; the second power restores a nonzero sum.
example : let z : Fin 2 → ℂ := fun i => if i = 0 then 1 else -1
    (∑ i, z i ^ 1) = 0 ∧ ‖∑ i, z i ^ 2‖ = 2 := by
  intro z
  have h₁ : (∑ i, z i ^ 1) = 0 := by
    norm_num [z, Fin.sum_univ_two]
  have h₂ : (∑ i, z i ^ 2) = 2 := by
    norm_num [z, Fin.sum_univ_two]
  exact ⟨h₁, h₂ ▸ Complex.norm_two⟩
