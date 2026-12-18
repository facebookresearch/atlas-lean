/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Cyclotomic.SevenPid
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! # Tests for principality in the seventh cyclotomic field -/

open scoped NumberField

-- The theorem applies to every ideal in an arbitrary presentation of the field.
example (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {7} ℚ K]
    (I : Ideal (𝓞 K)) : I.IsPrincipal :=
  (IsCyclotomicExtension.Rat.seven_pid K).principal I

-- For the standard presentation, principality gives class number one.
example : NumberField.classNumber (CyclotomicField 7 ℚ) = 1 := by
  have : IsCyclotomicExtension {7} ℚ (CyclotomicField 7 ℚ) :=
    CyclotomicField.isCyclotomicExtension 7 ℚ
  exact NumberField.classNumber_eq_one_iff.mpr (IsCyclotomicExtension.Rat.seven_pid _)
