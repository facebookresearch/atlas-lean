/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.EqualLengthSections

/-! # Tests for equal-length sections -/

open Cslib.Language

-- The two halves need not agree; their order matters.
example : [0] ∈ leftHalf ({[0, 1]} : Language ℕ) := ⟨[1], rfl, rfl⟩

example : [1] ∈ rightHalf ({[0, 1]} : Language ℕ) := ⟨[0], rfl, rfl⟩

example : [1] ∉ leftHalf ({[0, 1]} : Language ℕ) := by
  rintro ⟨y, _, h⟩
  change 1 :: y = [0, 1] at h
  cases h

-- The omitted flanks can differ from each other and from the middle.
example : [1] ∈ middleThird ({[0, 1, 2]} : Language ℕ) := ⟨[0], [2], rfl, rfl, rfl⟩

-- Being an interior substring is insufficient: both flanks must have the specified length.
example : [1] ∉ middleThird ({[0, 1, 2, 3]} : Language ℕ) := by
  rintro ⟨x, z, hx, hz, h⟩
  change x ++ [1] ++ z = [0, 1, 2, 3] at h
  simpa [hx, hz] using congrArg List.length h

-- Even the right total length is insufficient when the retained letter is in the wrong place.
example : [0] ∉ middleThird ({[0, 1, 2]} : Language ℕ) := by
  rintro ⟨x, z, hx, _, h⟩
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hx
  change a :: 0 :: z = [0, 1, 2] at h
  simp at h

example {α : Type*} (L : Language α) : [] ∈ leftHalf L ↔ [] ∈ L := by
  change (∃ y : List α, y.length = 0 ∧ [] ++ y ∈ L) ↔ _
  simp

example {α : Type*} (L : Language α) : [] ∈ rightHalf L ↔ [] ∈ L := by
  change (∃ x : List α, x.length = 0 ∧ x ++ [] ∈ L) ↔ _
  simp

example {α : Type*} (L : Language α) : [] ∈ middleThird L ↔ [] ∈ L := by
  change (∃ x z : List α, x.length = 0 ∧ z.length = 0 ∧ x ++ [] ++ z ∈ L) ↔ _
  simp

-- The closure API does not require a finite alphabet.
example {L : Language ℕ} (h : L.IsRegular) :
    (leftHalf L).IsRegular ∧ (rightHalf L).IsRegular ∧ (middleThird L).IsRegular :=
  ⟨IsRegular.leftHalf h, IsRegular.rightHalf h, IsRegular.middleThird h⟩
