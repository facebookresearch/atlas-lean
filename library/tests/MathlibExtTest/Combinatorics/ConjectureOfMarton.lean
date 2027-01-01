/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ConjectureOfMarton
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics.ConjectureOfMartonWanted.ConjectureOfMarton
open scoped Pointwise

-- A singleton has doubling one, so two cosets of a subgroup with one element cover it.
example (n : ℕ) (a : F n) :
    ∃ H : AddSubgroup (F n), Nat.card H ≤ 1 ∧ CovByVAdd (F n) 2 {a} (H : Set (F n)) := by
  simpa using theorem_1_2 n {a} 1 (Set.singleton_nonempty a) (by simp)

-- For doubling two the bound is `2 * 2 ^ 12 = 8192` cosets, in every dimension.
example (n : ℕ) {A : Set (F n)} (hA : A.Nonempty) (h : (A + A).ncard ≤ (2 : ℝ) * A.ncard) :
    ∃ H : AddSubgroup (F n), Nat.card H ≤ A.ncard ∧ CovByVAdd (F n) 8192 A (H : Set (F n)) := by
  have h' := theorem_1_2 n A 2 hA h
  rwa [show (2 : ℝ) * 2 ^ 12 = 8192 by norm_num] at h'

-- The theorem fails for the empty set, since every subgroup has an element.
example (n : ℕ) : ¬∃ H : AddSubgroup (F n), Nat.card H ≤ (∅ : Set (F n)).ncard := by
  rintro ⟨H, hH⟩
  have := Nat.card_pos (α := H)
  simp at hH
  omega
