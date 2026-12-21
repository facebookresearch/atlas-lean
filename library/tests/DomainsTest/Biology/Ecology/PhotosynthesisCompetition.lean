/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.PhotosynthesisCompetition
import Mathlib.Tactic.NormNum

/-!
# Tests for the photosynthesis competition model

* With every rate `1` and no migration, the parameters satisfy all of `Params`' hypotheses.
* For those parameters, the abiotic state `(0, 0, f₁, f₂, 0)`, from which the invasion analysis
  starts, is a zero of the vector field.
* A nonzero migration rate moves the abiotic state off the zero set: with `u₁ = 1` the first
  rate of change there is `1`.
-/

namespace DomainsTest.Biology.Ecology.PhotosynthesisCompetition

open Domains.Biology.Ecology.PhotosynthesisCompetition

/-- Every rate `1` and no migration from refugia. -/
def unitParams : Params where
  c := 1
  f₁ := 1
  f₂ := 1
  a := 1
  b := 1
  u₁ := 0
  u₂ := 0
  c_pos := one_pos
  f₁_pos := one_pos
  f₂_pos := one_pos
  a_pos := one_pos
  b_pos := one_pos
  u₁_nonneg := le_rfl
  u₂_nonneg := le_rfl

/-- The model's hypotheses are satisfiable. -/
example : Nonempty Params := ⟨unitParams⟩

/-- Without migration, the abiotic state `(0, 0, f₁, f₂, 0)` is a zero of the field. -/
example : photosynthesisField unitParams ⟨0, 0, unitParams.f₁, unitParams.f₂, 0⟩ =
    ⟨0, 0, 0, 0, 0⟩ := by
  simp [photosynthesisField, unitParams]

/-- The abiotic state is nonnegative. -/
example : IsNonneg ⟨0, 0, unitParams.f₁, unitParams.f₂, 0⟩ := by
  simp [IsNonneg, unitParams]

/-- With migration rate `u₁ = 1`, anoxygenic bacteria enter the abiotic state at rate `1`. -/
example : (photosynthesisField { unitParams with u₁ := 1, u₁_nonneg := zero_le_one }
    ⟨0, 0, 1, 1, 0⟩).x₁ = 1 := by
  simp [photosynthesisField, unitParams]

end DomainsTest.Biology.Ecology.PhotosynthesisCompetition
