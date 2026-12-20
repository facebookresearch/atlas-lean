/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.SylvesterSequenceSylvesterNePowAddOrSubOne

open MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted

example (a m : ℕ) (ha : 2 ≤ a) (hm : 2 ≤ m) :
    (sylvesterNumber 0 : ℤ) ≠ (a : ℤ) ^ m + 1 :=
  fun h => sylvester_ne_pow_add_or_sub_one 0 (by decide) (by decide) ⟨a, m, ha, hm, .inl h⟩

example (a m : ℕ) (ha : 2 ≤ a) (hm : 2 ≤ m) :
    (sylvesterNumber 5 : ℤ) ≠ (a : ℤ) ^ m - 1 :=
  fun h => sylvester_ne_pow_add_or_sub_one 5 (by decide) (by decide) ⟨a, m, ha, hm, .inr h⟩

example (a m : ℕ) (ha : 2 ≤ a) (hm : 2 ≤ m) :
    (sylvesterNumber 3 : ℤ) ≠ (a : ℤ) ^ m + 1 ∧
    (sylvesterNumber 3 : ℤ) ≠ (a : ℤ) ^ m - 1 := by
  have h := sylvester_ne_pow_add_or_sub_one 3 (by decide) (by decide)
  exact ⟨fun e => h ⟨a, m, ha, hm, .inl e⟩, fun e => h ⟨a, m, ha, hm, .inr e⟩⟩
