/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CyclotomicFrobeniusResidue

import Mathlib.NumberTheory.Cyclotomic.Basic

open MetaMathlibExt
open scoped NumberField

example (a : 𝓞 (CyclotomicField 5 ℚ)) : ∃ k : ℤ,
    (5 : 𝓞 (CyclotomicField 5 ℚ)) ∣ a^5 - k := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : NeZero (5:ℚ) := ⟨by decide⟩
  let : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  exact cyclotomic_pth_power_integer_residue (p := 5) _ a
