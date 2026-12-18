/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.MonochromaticDilates

/-!
# Tests for monochromatic sumsets with two dilations
-/

-- A singleton offset set, with the slopes given in decreasing order.
example (χ : ℕ+ → Bool) :
    ∃ (x : ℕ+) (C : Set ℕ+) (c : Bool), C.Infinite ∧
      ∀ y ∈ C, χ (x + 2 * y) = c ∧ χ (x + 1 * y) = c := by
  obtain ⟨B, C, c, hB, hC, hχ⟩ :=
    PNat.exists_monochromatic_two_dilates 1 2 1 χ
  have hcard : B.card = 1 := hB
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
  exact ⟨x, C, c, hC, hχ x (by simp)⟩

-- The low bit gives a concrete coloring for two distinct offsets.
example :
    ∃ (B : Finset ℕ+) (C : Set ℕ+) (c : Bool), B.card = 2 ∧ C.Infinite ∧
      ∀ x ∈ B, ∀ y ∈ C, (x + 1 * y).val.testBit 0 = c ∧ (x + 2 * y).val.testBit 0 = c :=
  PNat.exists_monochromatic_two_dilates 2 1 2 (fun n => n.val.testBit 0)

-- Agreement at slopes 1 and 2 forces every parameter to be even.
example : ∃ C : Set ℕ+, C.Infinite ∧ ∀ y ∈ C, y.val % 2 = 0 := by
  obtain ⟨B, C, c, hB, hC, hχ⟩ :=
    PNat.exists_monochromatic_two_dilates 1 1 2 (fun n => n.val.testBit 0)
  have hcard : B.card = 1 := hB
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
  refine ⟨C, hC, fun y hy => ?_⟩
  have colors := hχ x (by simp) y hy
  have hbit : ((x : ℕ) + 1 * y.val).testBit 0 = ((x : ℕ) + 2 * y.val).testBit 0 :=
    colors.1.trans colors.2.symm
  have hmod : ((x : ℕ) + 1 * y.val) % 2 = 1 ↔ ((x : ℕ) + 2 * y.val) % 2 = 1 := by
    simp only [Nat.mod_two_eq_one_iff_testBit_zero, hbit]
  omega

-- The theorem also applies when the two slopes coincide.
example (χ : ℕ+ → Bool) :
    ∃ (B : Finset ℕ+) (C : Set ℕ+) (c : Bool), B.card = 2 ∧ C.Infinite ∧
      ∀ x ∈ B, ∀ y ∈ C, χ (x + 2 * y) = c ∧ χ (x + 2 * y) = c :=
  PNat.exists_monochromatic_two_dilates 2 2 2 χ
