/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosLovaszCoverFamily

open MathlibExt.Combinatorics.ErdosLovaszCoverFamilyErdosProblem21Wanted

-- At order one the cover test includes the empty set.
example : IsErdosLovaszFamily 1 {{7}} := by
  simp [IsErdosLovaszFamily]

-- The bound is uniform in n, and the test set need not belong to the ground set.
example : ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ F : Finset (Finset ℕ), F.card ≤ C * n ∧
    (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ D ∈ F, (A ∩ D).Nonempty) ∧
    ∀ S : Finset ℕ, S.card < n → ∃ A ∈ F, Disjoint S A := by
  obtain ⟨C, h⟩ := intersectingFamilyFullCoverLinearSize_holds
  refine ⟨C, fun n hn ↦ ?_⟩
  obtain ⟨F, ⟨hF, hI, hS⟩, hb⟩ := h n hn
  exact ⟨F, hb, hF, hI, fun S hs ↦ hS S (by omega)⟩
