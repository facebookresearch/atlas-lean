/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MissingQuadraticStepAtCyclotomicLevelThirtyFive

open IntermediateField IsCyclotomicExtension MetaMathlibExt

example {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {35} ℚ K]
    (z : K) (hz : IsPrimitiveRoot z 35) : Module.finrank ℚ ℚ⟮z+z⁻¹⟯ = 12 := by
  obtain ⟨_, _, _, _, hr, _⟩ :=
    the_quadratic_step_missing_from_the_compositum_of_the_real_fifth_and_seventh_root_fields z hz
  exact hr
