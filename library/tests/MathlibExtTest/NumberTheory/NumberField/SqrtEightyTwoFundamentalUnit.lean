/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.SqrtEightyTwoFundamentalUnit

example : ∃ ε : (Zsqrtd 82)ˣ, (ε : Zsqrtd 82).norm = -1 ∧
    ∀ u : (Zsqrtd 82)ˣ, ∃ k : ℤ, u = ε ^ k ∨ u = -(ε ^ k) := by
  obtain ⟨ε, he, h⟩ := Zsqrtd.exists_fundamentalUnit_eightyTwo
  exact ⟨ε, by rw [he]; decide, h⟩

#print axioms Zsqrtd.exists_fundamentalUnit_eightyTwo
