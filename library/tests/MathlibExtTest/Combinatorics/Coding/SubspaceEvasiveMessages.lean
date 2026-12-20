/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.SubspaceEvasiveMessages
import Mathlib.Algebra.Field.ZMod

/-! # Checks for affine message pruning and retained cardinality -/

namespace MathlibExtTest.Combinatorics.Coding.SubspaceEvasiveMessages

open MathlibExt.Combinatorics.Coding.SubspaceEvasiveMessages Finset Module

private abbrev Ternary := Fin 4 → ZMod 3

-- Each ternary plane has nine points. One pool of fifteen messages in the 81-point ambient
-- space meets *every* affine plane in at most seven points, not just a chosen linear plane.
open scoped Classical in
example : ∃ P : Finset Ternary, P.card = 15 ∧ ∀ A : AffineSubspace (ZMod 3) Ternary,
    finrank (ZMod 3) A.direction ≤ 2 → (P.filter (· ∈ A)).card ≤ 7 := by
  have h : 81 ^ (2 + 1) * (3 ^ 2).choose 8 * Nat.choose 15 8 < Nat.choose 81 8 := by
    decide +kernel
  obtain ⟨P, hc, hp⟩ := exists_pool_of_choose_lt (ZMod 3) Ternary (s := 2) (M := 15) (r := 8)
    (by decide) (by decide) (by simp [Ternary, ZMod.card]) (by simpa [Ternary, ZMod.card] using h)
  refine ⟨P, hc, fun A hA ↦ ?_⟩
  have h := hp A hA (P.filter (· ∈ A)) (fun _ hx ↦ (mem_filter.mp hx).2)
  rw [inter_eq_right.mpr (filter_subset _ _)] at h
  omega

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- Keep 32 out of 40 symbols' worth of base-five messages. Each two-dimensional candidate
-- flat has 25 points; even its full candidate list has at most 20 retained messages.
example : ∃ P : Finset (Fin 40 → ZMod 5), P.card = 5 ^ 32 ∧
    ∀ A : AffineSubspace (ZMod 5) (Fin 40 → ZMod 5), finrank (ZMod 5) A.direction ≤ 2 →
      ∀ D : Finset (Fin 40 → ZMod 5), (∀ x ∈ D, x ∈ A) → (P ∩ D).card < 21 := by
  simpa only [ZMod.card, Nat.reduceSub] using exists_dense_pool (ZMod 5) (k := 40) (s := 2)
    (e := 8) (r := 21) (by decide) (by decide) (by rw [ZMod.card]; decide) (by decide)

end MathlibExtTest.Combinatorics.Coding.SubspaceEvasiveMessages
