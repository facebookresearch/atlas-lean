/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.LengthIndexedExtensions

/-! # Tests for regularity of prefixes with prescribed extension lengths -/

namespace Language

variable {α : Type*}

private def withSuffix (L : Language α) (f : ℕ → ℕ) : Language α :=
  {x | ∃ y : List α, x ++ y ∈ L ∧ y.length = f x.length}

example {L : Language α} (hL : L.IsRegular) : (withSuffix L (· ^ 2)).IsRegular :=
  hL.squareLengthExtension

example {L : Language α} (hL : L.IsRegular) : (withSuffix L (2 ^ ·)).IsRegular :=
  hL.expLengthExtension

example {L : Language α} (hL : L.IsRegular) : (withSuffix L Nat.fib).IsRegular :=
  hL.fibLengthExtension

-- The empty prefix needs no suffix in (a) and (c), but needs one letter in (b).
example (L : Language α) : [] ∈ withSuffix L (· ^ 2) ↔ [] ∈ L := by
  change (∃ y : List α, [] ++ y ∈ L ∧ y.length = 0) ↔ _
  simp

example (L : Language α) : [] ∈ withSuffix L Nat.fib ↔ [] ∈ L := by
  change (∃ y : List α, [] ++ y ∈ L ∧ y.length = 0) ↔ _
  simp

example (L : Language α) : [] ∈ withSuffix L (2 ^ ·) ↔ ∃ a : α, [a] ∈ L := by
  change (∃ y : List α, [] ++ y ∈ L ∧ y.length = 1) ↔ _
  constructor
  · rintro ⟨y, hy, hlen⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
    exact ⟨a, hy⟩
  · rintro ⟨a, ha⟩
    exact ⟨[a], ha, rfl⟩

-- The extension need not repeat the prefix: it can use an entirely different letter.
example : [false, false, false] ∈ withSuffix ({[false, false, false, true, true]} : Language Bool)
    Nat.fib :=
  ⟨[true, true], rfl, rfl⟩

end Language
