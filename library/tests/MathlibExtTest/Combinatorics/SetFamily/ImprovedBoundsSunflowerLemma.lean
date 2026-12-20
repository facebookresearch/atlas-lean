/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SetFamily.ImprovedBoundsSunflowerLemma

/-! # Tests for the improved sunflower bound -/

open Finset MathlibExt.Combinatorics.SetFamily.SunflowerLemma
open MathlibExt.Combinatorics.ImprovedBoundsSunflowerLemmaWanted

namespace MathlibExtTest.Combinatorics.SetFamily.ImprovedBoundsSunflowerLemma

-- At width one the explicit threshold is `128 r`: more than `384` sets of size at most one contain
-- a sunflower with three petals.
example {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (h : ∀ A ∈ F, #A ≤ 1)
    (hF : 384 < #F) : ∃ S ⊆ F, #S = 3 ∧ IsDeltaSystem S :=
  exists_isDeltaSystem_of_log_pow_lt_card 3 1 F h (by simpa using hF)

-- The finite bound applies to families whose members have different sizes.
example {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (h : ∀ A ∈ F, #A ≤ 4)
    (hF : (128 * 3 * 3) ^ 4 < #F) : ∃ S ⊆ F, #S = 3 ∧ IsDeltaSystem S :=
  exists_isDeltaSystem_of_log_pow_lt_card 3 4 F h
    (by rw [show Nat.log 2 4 = 2 by decide]; exact hF)

-- The ground type may be infinite.
example (F : Finset (Finset ℕ)) (h : ∀ A ∈ F, #A ≤ 1) (hF : 384 < #F) :
    ∃ S ⊆ F, #S = 3 ∧ IsDeltaSystem S :=
  exists_isDeltaSystem_of_log_pow_lt_card 3 1 F h (by simpa using hF)

-- Theorem 1.4 specialised to three petals and width two, for a finite ground type.
example : ∃ c : ℝ, ∀ (X : Type) [Finite X] (ℱ : Set (Set X)), Set.IsSystem 2 ℱ →
    MathlibExt.Combinatorics.ImprovedBoundsSunflowerLemma.lowerBound 3 c 2 ≤ ℱ.ncard →
      ∃ S ⊆ ℱ, Set.IsSunflower 3 S := by
  obtain ⟨c, hc⟩ := ImprovedBoundsSunflowerLemma.theorem_1_4.{0}
  exact ⟨c, fun X _ ℱ => hc 3 2 le_rfl le_rfl X ℱ⟩

-- The Bell–Chueluecha–Warnke form with an unspecified constant, for three petals and sets of size
-- two over `ℕ`.
example : ∃ C : ℝ, ∀ ℱ : Set (Set ℕ), (∀ A ∈ ℱ, A.ncard = 2) →
    (C * 3 * Real.log 2) ^ 2 ≤ ℱ.ncard → ∃ S ⊆ ℱ, Set.IsSunflower 3 S := by
  obtain ⟨C, hC⟩ := ImprovedBoundsSunflowerLemma.exists_isSunflower_of_log_pow_le_ncard.{0}
  exact ⟨C, fun ℱ h hcard => hC 3 2 (by norm_num) le_rfl ℕ ℱ h (by exact_mod_cast hcard)⟩

end MathlibExtTest.Combinatorics.SetFamily.ImprovedBoundsSunflowerLemma
