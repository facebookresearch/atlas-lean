/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Coding.RandomNestedDistanceProfile
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Two-level binary inner generators -/

namespace Cslib.CodingTheory.RandomNestedDistanceProfileTest

open RandomNestedDistanceProfile Finset Matrix

private abbrev B := ZMod 2
private def levels : Fin 2 → Fin 2 := id
private def radii : Fin 2 → ℕ := ![0, 1]
private def short : Matrix (Fin 2) (Fin 3) B := !![1, 0, 0; 0, 1, 0]
private def good : Matrix (Fin 2) (Fin 3) B := !![1, 0, 0; 0, 1, 1]

-- Both matrices are injective on the entire message space. Only the second achieves distance
-- two on the final one-dimensional suffix, because only its second row has weight two.
example : short ∉ bad B levels 3 (fun _ ↦ 0) ∧ short ∈ bad B levels 3 radii ∧
    good ∉ bad B levels 3 radii := by decide +kernel

-- Two messages start in the first block and one in the second. There are 40 failing matrices
-- out of 64; the stratified union bound counts (2·1+1·4)/8 = 3/4.
example : (layer B levels 0).card = 2 ∧ (layer B levels 1).card = 1 ∧
    (bad B levels 3 radii).card = 40 := by decide +kernel

example : ((bad B levels 3 radii).card : ℝ) / 64 ≤ 3 / 4 := by
  have hb := failure_fraction_le B levels 3 radii (by decide +kernel)
  have c₀ : (live levels 0).card = 2 := by decide
  have c₁ : (live levels 1).card = 1 := by decide
  have c₂ : (live levels 2).card = 0 := by decide
  have cG : Fintype.card (Matrix (Fin 2) (Fin 3) B) = 64 := by decide +kernel
  norm_num [cG, Fin.sum_univ_two, radii, c₀, c₁, c₂, ZMod.card, sum_range_succ, Nat.choose] at hb ⊢
  exact hb

end Cslib.CodingTheory.RandomNestedDistanceProfileTest
