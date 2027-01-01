/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Computability.Complexity.Subexponential
import Mathlib.Tactic

/-! # Tests for subexponential time classes and infinitely-often classes -/

namespace Cslib.Complexity.Classes

-- Membership in `SUBEXP` means membership in `DTIME(⌈2^(n^ε)⌉)` for every real `ε > 0`.
example (L : Set (List Bool)) : L ∈ SUBEXP ↔
    ∀ ε : ℝ, 0 < ε → L ∈ Turing.MultiTapeTM.DTIME fun n ↦ ⌈(2 : ℝ) ^ ((n : ℝ) ^ ε)⌉₊ := by
  simp [SUBEXP]

-- Membership in `NSUBEXP` means membership in `NTIME(⌈2^(n^ε)⌉)` for every real `ε > 0`.
example (L : Set (List Bool)) : L ∈ NSUBEXP ↔
    ∀ ε : ℝ, 0 < ε → L ∈ NTIME fun n ↦ ⌈(2 : ℝ) ^ ((n : ℝ) ^ ε)⌉₊ := by
  simp [NSUBEXP]

-- Every class is contained in its infinitely-often version.
example {α : Type*} (C : Set (Set (List α))) : C ⊆ ioClass C :=
  fun L hL ↦ ⟨L, hL, by simpa using Set.infinite_univ⟩

-- The words of odd length agree with the empty language on all words of each even length `n`,
-- so this language belongs to the infinitely-often version of the class `{∅}`.
example : {w : List Bool | Odd w.length} ∈ ioClass {(∅ : Set (List Bool))} := by
  have hinj : Function.Injective fun k : ℕ ↦ 2 * k := fun a b h ↦ by simp only at h; omega
  refine ⟨∅, rfl, (Set.infinite_range_of_injective hinj).mono ?_⟩
  rintro _ ⟨k, rfl⟩
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_and, iff_false, not_and]
  rintro ⟨m, hm⟩ hlen
  omega

-- Taking infinitely-often versions is monotone in the class.
example {α : Type*} {C D : Set (Set (List α))} (h : C ⊆ D) : ioClass C ⊆ ioClass D :=
  fun _ ⟨M, hM, hinf⟩ ↦ ⟨M, h hM, hinf⟩

end Cslib.Complexity.Classes
