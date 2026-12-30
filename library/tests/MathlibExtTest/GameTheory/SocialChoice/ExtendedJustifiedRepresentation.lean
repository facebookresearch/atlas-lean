/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Lattice
import MathlibExt.GameTheory.SocialChoice.ExtendedJustifiedRepresentation
import MathlibExt.GameTheory.SocialChoice.ParticipatoryBudgeting
import MathlibExt.GameTheory.SocialChoice.ProportionalJustifiedRepresentation

/-! # Committee size, individual representation and the unit-cost budgeting convention -/

open MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
open MathlibExt.GameTheory.SocialChoice.ParticipatoryBudgeting

-- With three voters and two seats, a group needs two voters at level one and three at
-- level two. Only the first voter approves both winners. The common choices 0 and 1 lose.
example : IsEJRCommittee (![{0, 1, 2, 3}, {0, 1, 2}, {0, 1}] : Fin 3 → Finset (Fin 4))
    2 (by decide) (by decide) {2, 3} := by
  refine ⟨by decide, ?_⟩
  intro ℓ hℓ hℓk N
  rw [(cohesiveGroup _ _ _ _ _ _ _).2]
  rcases (by omega : ℓ = 1 ∨ ℓ = 2) with rfl | rfl <;> revert N <;> decide

-- Remove just the first voter's approval of 2. The whole group still approves both
-- winners between them, but no single voter approves two winners.
example :
    let A : Fin 3 → Finset (Fin 4) := ![{0, 1, 3}, {0, 1, 2}, {0, 1}]
    ProvidesPJR A 2 (by decide) (by decide) {2, 3} ∧
      ¬ IsEJRCommittee A 2 (by decide) (by decide) {2, 3} := by
  intro A
  unfold A
  constructor
  · refine ⟨by decide, ?_⟩
    intro ℓ hℓ hℓk N
    rw [(cohesiveGroup _ _ _ _ _ _ _).2]
    rcases (by omega : ℓ = 1 ∨ ℓ = 2) with rfl | rfl <;> revert N <;> decide
  · intro h
    have bad := h.2 2 (by decide) le_rfl Finset.univ (by
      rw [(cohesiveGroup _ _ _ _ _ _ _).2]
      decide)
    revert bad
    decide

-- A single winner cannot fill two seats, even if every voter approves only that winner.
example : ¬ IsEJRCommittee (fun _ : Fin 1 => ({0} : Finset (Fin 2)))
    2 (by decide) (by decide) {0} := by
  intro h
  exact (by decide : ({0} : Finset (Fin 2)).card ≠ 2) h.1

-- With no voters the empty group qualifies at level one and supplies no witness.
example : ¬ IsEJRCommittee (Fin.elim0 : Fin 0 → Finset (Fin 1)) 1 le_rfl (by decide) {0} := by
  intro h
  obtain ⟨i, _, _⟩ := h.2 1 le_rfl le_rfl ∅ (by
    rw [(cohesiveGroup _ _ _ _ _ _ _).2]
    decide)
  exact Fin.elim0 i

-- Budgeting quantifies over nonempty groups and arbitrary outcomes. With unit costs,
-- exactly two extra conditions recover the committee predicate.
example {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (I : PBInstance V C) {k : ℕ} (hk : 1 ≤ k) (hkC : k ≤ Fintype.card C)
    (hc : ∀ c, I.cost c = 1) (hb : I.budget = k) (W : Finset C) :
    IsEJRCommittee I.ballot k hk hkC W ↔
      W.card = k ∧ 0 < Fintype.card V ∧ I.SatisfiesApprovalEJR W := by
  rw [(I.unitCost_committeeElection hc hb).2.2.1 W]
  have common (N : Finset V) :
      (Finset.univ.filter fun c => ∀ i ∈ N, c ∈ I.ballot i) = N.inf I.ballot := by
    ext c
    simp [Finset.mem_inf]
  constructor
  · rintro ⟨hw, h⟩
    have hn : 0 < Fintype.card V := by
      by_contra hzero
      have hz : Fintype.card V = 0 := by omega
      obtain ⟨i, hi, _⟩ := h 1 le_rfl hk ∅ (by
        rw [(cohesiveGroup _ _ _ _ _ _ _).2]
        simpa [hz] using hk.trans hkC)
      exact Finset.notMem_empty i hi
    refine ⟨hw, hn, ?_⟩
    intro ℓ N hne hsize hshared
    by_cases hℓ : 1 ≤ ℓ
    · have hℓk : ℓ ≤ k := Nat.le_of_mul_le_mul_right
        (hsize.trans (Nat.mul_le_mul_left k N.card_le_univ)) hn
      apply h ℓ hℓ hℓk N
      rw [(cohesiveGroup _ _ _ _ _ _ _).2, common]
      exact ⟨hsize, hshared⟩
    · obtain ⟨i, hi⟩ := hne
      exact ⟨i, hi, by omega⟩
  · rintro ⟨hw, hn, h⟩
    refine ⟨hw, ?_⟩
    intro ℓ hℓ hℓk N hN
    rw [(cohesiveGroup _ _ _ _ _ _ _).2, common] at hN
    refine h ℓ N ?_ hN.1 hN.2
    have hpos : 0 < k * N.card := (Nat.mul_pos hℓ hn).trans_le hN.1
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hpos
