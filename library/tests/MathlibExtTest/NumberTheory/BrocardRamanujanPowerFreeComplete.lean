/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BrocardRamanujanPowerFreeComplete
import Mathlib.Tactic.NormNum

/-! # Tests for `BrocardRamanujanPowerFreeComplete` -/

namespace MathlibExtTest.NumberTheory.BrocardRamanujanPowerFreeComplete

open MetaMathlibExt Nat

/-- Positive test: `(4, 5)` satisfies the hypotheses of `brocardRamanujan_sevenFree_subset`
and belongs to `{(4, 5), (5, 11), (7, 71)}`. -/
example : (4, 5) ∈ ({(4, 5), (5, 11), (7, 71)} : Set (ℕ × ℕ)) := by
  refine brocardRamanujan_sevenFree_subset ⟨by decide, Or.inl ?_⟩
  refine ⟨by decide, by decide, fun p hp hdvd => ?_⟩
  have hle : p ^ 7 ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have h2 : 2 ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left hp.two_le 7
  omega

/-- Positive test: `(5, 11)` satisfies `5! + 1 = 11^2` with `11 - 1 = 10` seven-free,
and is placed in `{(4, 5), (5, 11), (7, 71)}` by `brocardRamanujan_sevenFree_subset`. -/
example : (5, 11) ∈ ({(4, 5), (5, 11), (7, 71)} : Set (ℕ × ℕ)) := by
  refine brocardRamanujan_sevenFree_subset ⟨by decide, Or.inl ?_⟩
  refine ⟨by decide, by decide, fun p hp hdvd => ?_⟩
  have hle : p ^ 7 ≤ 10 := Nat.le_of_dvd (by decide) hdvd
  have h2 : 2 ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left hp.two_le 7
  omega

/-- Positive test: `(7, 71)` satisfies `7! + 1 = 71^2` with `71 - 1 = 70` seven-free,
and is placed in `{(4, 5), (5, 11), (7, 71)}` by `brocardRamanujan_sevenFree_subset`. -/
example : (7, 71) ∈ ({(4, 5), (5, 11), (7, 71)} : Set (ℕ × ℕ)) := by
  refine brocardRamanujan_sevenFree_subset ⟨by decide, Or.inl ?_⟩
  refine ⟨by decide, by decide, fun p hp hdvd => ?_⟩
  have hle : p ^ 7 ≤ 70 := Nat.le_of_dvd (by decide) hdvd
  have h2 : 2 ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left hp.two_le 7
  omega

/-- Genuine negative boundary test: `(6, 27)` has `27 - 1 = 26` seven-free, yet is NOT in
`{(4, 5), (5, 11), (7, 71)}` because `6! + 1 = 721 ≠ 729 = 27^2`. -/
example : (27 - 1 : ℕ).IsPowerFree 7 ∧ (6, 27) ∉ ({(4, 5), (5, 11), (7, 71)} : Set (ℕ × ℕ)) := by
  refine ⟨⟨by decide, by decide, fun p hp hdvd => ?_⟩, by decide⟩
  have hle : p ^ 7 ≤ 26 := Nat.le_of_dvd (by decide) hdvd
  have h2 : 2 ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left hp.two_le 7
  omega

/-- Genuine negative boundary test: `128 = 2 ^ 7` is not `7`-free, confirming the `7`-free
boundary condition is genuinely nontrivial. -/
example : ¬ (128 : ℕ).IsPowerFree 7 := by
  intro h
  exact h.not_dvd Nat.prime_two dvd_rfl

end MathlibExtTest.NumberTheory.BrocardRamanujanPowerFreeComplete
