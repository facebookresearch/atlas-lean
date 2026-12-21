/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.SimpleGroupOrderSixty
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! # Tests for the classification of simple groups of order sixty -/

private abbrev A₅ := alternatingGroup (Fin 5)

private theorem card_five_alternating : Nat.card A₅ = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

-- Use a different five-letter carrier, rather than the identity equivalence on `Fin 5`.
example : Nonempty (alternatingGroup (Option (Fin 4)) ≃* A₅) := by
  have : IsSimpleGroup (alternatingGroup (Option (Fin 4))) :=
    alternatingGroup.isSimpleGroup (by simp)
  apply IsSimpleGroup.nonempty_mulEquiv_alternatingGroup_of_card_eq_sixty
  rw [nat_card_alternatingGroup]
  norm_num [Nat.factorial]

-- Order alone is insufficient: the cyclic group of order sixty is not isomorphic to A₅.
example : Nat.card (Multiplicative (ZMod 60)) = 60 ∧
    ¬ Nonempty (Multiplicative (ZMod 60) ≃* A₅) := by
  have hc : Nat.card (Multiplicative (ZMod 60)) = 60 := by simp
  refine ⟨hc, fun ⟨e⟩ ↦ ?_⟩
  have : IsSimpleGroup A₅ := alternatingGroup.isSimpleGroup (by simp)
  have h := Group.is_simple_iff_prime_card.mp e.isSimpleGroup
  rw [hc] at h
  exact (by decide : ¬ Nat.Prime 60) h

-- Simplicity alone is insufficient: a group of prime order two has the wrong cardinality.
example : IsSimpleGroup (Multiplicative (ZMod 2)) ∧
    ¬ Nonempty (Multiplicative (ZMod 2) ≃* A₅) := by
  have hc : Nat.card (Multiplicative (ZMod 2)) = 2 := by simp
  refine ⟨isSimpleGroup_of_prime_card hc, fun ⟨e⟩ ↦ ?_⟩
  have h := Nat.card_congr e.toEquiv
  rw [hc, card_five_alternating] at h
  contradiction
