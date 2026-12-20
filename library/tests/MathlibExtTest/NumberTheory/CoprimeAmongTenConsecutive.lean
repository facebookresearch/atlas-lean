/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CoprimeAmongTenConsecutive
import Mathlib.Tactic

-- The interval 49 through 58 has two multiples of seven.
example : ∃ x ∈ Finset.Icc 49 58, ∀ y ∈ (Finset.Icc 49 58).erase x, Nat.Coprime x y := by
  obtain ⟨x,hx,h⟩ := Nat.exists_coprime_prod_ten_consecutive 49 (by decide)
  exact ⟨x,hx,Nat.coprime_prod_right_iff.mp h⟩
