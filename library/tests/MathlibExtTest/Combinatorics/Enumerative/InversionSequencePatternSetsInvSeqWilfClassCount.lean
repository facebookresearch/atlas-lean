/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilfClassCount
import Mathlib.Data.Set.Card

/-!
# Tests for the number of I-Wilf classes of sets of length-3 patterns

For every size from 5 to 12 the class count gives, by the pigeonhole principle, two different
equivalent sets, and also two sets that are not equivalent. For size 13 it gives one class.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilfClassCount

open MetaMathlibExt

private abbrev P : Finset (Fin 3 → ℕ) := {![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1],
  ![0, 1, 2], ![0, 2, 1], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1],
  ![2, 1, 0]}

/-- The counts of the inversion sequences that avoid `B`. -/
private noncomputable abbrev cnt (B : Finset (Fin 3 → ℕ)) : ℕ → ℕ :=
  invSeqAvoidCount (B : Set (Fin 3 → ℕ))

/-- The number of classes of the sets of `d` patterns. -/
private noncomputable abbrev w (d : ℕ) : ℕ :=
  Nat.card ↥(cnt '' (P.powersetCard d : Set (Finset (Fin 3 → ℕ))))

private theorem counts : w 5 = 219 ∧ w 6 = 167 ∧ w 7 = 105 ∧ w 8 = 61 ∧ w 9 = 35 ∧ w 10 = 21 ∧
    w 11 = 10 ∧ w 12 = 4 ∧ w 13 = 1 :=
  invSeq_wilfClassCount

/-- Two different sets of `d` patterns are equivalent, and two are not. -/
private def Mixed (d : ℕ) : Prop :=
  (∃ A ∈ P.powersetCard d, ∃ B ∈ P.powersetCard d, A ≠ B ∧ cnt A = cnt B) ∧
    ∃ A ∈ P.powersetCard d, ∃ B ∈ P.powersetCard d, cnt A ≠ cnt B

private theorem mixed {d c : ℕ} (hw : w d = c) (h1 : 1 < c) (h2 : c < Nat.choose 13 d) :
    Mixed d := by
  classical
  have hP : P.card = 13 := by decide +kernel
  rw [w, Nat.card_coe_set_eq, ← Finset.coe_image, Set.ncard_coe_finset] at hw
  constructor
  · refine Finset.exists_ne_map_eq_of_card_image_lt ?_
    rwa [hw, Finset.card_powersetCard, hP]
  · rw [← hw, Finset.one_lt_card] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := h1
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨A, hA, B, hB, hab⟩

example : Mixed 5 := mixed counts.1 (by decide) (by decide)

example : Mixed 6 := mixed counts.2.1 (by decide) (by decide)

example : Mixed 7 := mixed counts.2.2.1 (by decide) (by decide)

example : Mixed 8 := mixed counts.2.2.2.1 (by decide) (by decide)

example : Mixed 9 := mixed counts.2.2.2.2.1 (by decide) (by decide)

example : Mixed 10 := mixed counts.2.2.2.2.2.1 (by decide) (by decide)

example : Mixed 11 := mixed counts.2.2.2.2.2.2.1 (by decide) (by decide)

example : Mixed 12 := mixed counts.2.2.2.2.2.2.2.1 (by decide) (by decide)

/-- For size 13 all counts agree with those of the set of all patterns. -/
example : ∀ B ∈ P.powersetCard 13, cnt B = cnt P := by
  classical
  have h := counts.2.2.2.2.2.2.2.2
  rw [w, Nat.card_coe_set_eq, Set.ncard_eq_one] at h
  obtain ⟨a, ha⟩ := h
  have key (B : Finset (Fin 3 → ℕ)) (hB : B ∈ P.powersetCard 13) : cnt B = a :=
    Set.mem_singleton_iff.mp (ha ▸ Set.mem_image_of_mem cnt (Finset.mem_coe.mpr hB))
  intro B hB
  rw [key B hB, key P (Finset.mem_powersetCard.mpr ⟨subset_rfl, by decide +kernel⟩)]

end MathlibExtTest.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilfClassCount
