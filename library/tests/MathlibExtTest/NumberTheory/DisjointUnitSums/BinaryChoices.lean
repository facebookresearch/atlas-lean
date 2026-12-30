/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DisjointUnitSums.BinaryChoices

/-! # Binary choices with one odd part -/

open MathlibExt.NumberTheory.DisjointUnitSums

example (x : ZMod 17) : ∃ S : Finset ℕ, (∀ n ∈ S, ∃ j ≤ 4, n = 2 ^ j) ∧
    ∑ n ∈ S, (n : ZMod 17)⁻¹ = x := by
  have hp : Fact (Nat.Prime 17) := ⟨by decide⟩
  have h (a : ZMod 17) : a.val ≤ 2 ^ 4 := Nat.le_of_lt_succ (ZMod.val_lt a)
  obtain ⟨S, hS, he⟩ := binary_cover (J := 4) (by decide +revert : (2 : ZMod 17) ≠ 0)
    {1} (by simp) (fun a => ⟨fun _ => a.val, fun _ => h a, by simp⟩) x
  exact ⟨S, by simpa using hS, he⟩
