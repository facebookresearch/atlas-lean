/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ExtendedJustifiedRepresentation
import MathlibExt.GameTheory.SocialChoice.ProportionalJustifiedRepresentation

/-! # Tests for extended justified representation

Two voters approve `{0, 1, 2}` and `{0, 1, 3}` among five candidates, and the committee size is
`2`. The committee `{0, 1}` provides EJR; the committee `{2, 3}` provides proportional justified
representation but not EJR. A set with other than `2` members does not provide EJR, and with no
voters no set provides EJR. -/

open MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

-- Two voters approve `{0, 1, 2}` and `{0, 1, 3}` among five candidates; the committee size is 2.
private def ballots : Fin 2 → Finset (Fin 5) := ![{0, 1, 2}, {0, 1, 3}]

/-- The committee `{0, 1}` provides EJR. -/
example : ProvidesEJR ballots 2 (by decide) (by simp) {0, 1} := by
  rw [providesEJR_iff]
  refine ⟨by decide, fun ℓ hℓ hℓk N hN => ?_⟩
  rw [(cohesiveGroup _ _ _ _ _ _ _).2] at hN
  rcases (by omega : ℓ = 1 ∨ ℓ = 2) with rfl | rfl <;> revert N <;> decide

/-- The committee `{2, 3}` does not provide EJR. -/
example : ¬ ProvidesEJR ballots 2 (by decide) (by simp) {2, 3} := by
  rw [providesEJR_iff]
  rintro ⟨-, h⟩
  have h2 := h 2 (by decide) le_rfl Finset.univ (by rw [(cohesiveGroup _ _ _ _ _ _ _).2]; decide)
  revert h2
  decide

/-- The committee `{2, 3}` provides proportional justified representation. -/
example : ProvidesPJR ballots 2 (by decide) (by simp) {2, 3} := by
  refine ⟨by decide, fun ℓ hℓ hℓk N hN => ?_⟩
  rw [(cohesiveGroup _ _ _ _ _ _ _).2] at hN
  rcases (by omega : ℓ = 1 ∨ ℓ = 2) with rfl | rfl <;> revert N <;> decide

/-- A set with other than `2` members does not provide EJR. -/
example : ¬ ProvidesEJR ballots 2 (by decide) (by simp) {0, 1, 2} := by
  rw [providesEJR_iff]
  exact fun h => absurd h.1 (by decide)

/-- With no voters, no set provides EJR. -/
example (A : Empty → Finset (Fin 2)) (W : Finset (Fin 2)) :
    ¬ ProvidesEJR A 1 le_rfl (by simp) W := by
  rw [providesEJR_iff]
  rintro ⟨-, h⟩
  have h1 := h 1 le_rfl le_rfl ∅ (by rw [(cohesiveGroup _ _ _ _ _ _ _).2]; simp)
  simp at h1
