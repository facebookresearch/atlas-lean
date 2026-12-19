/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ApprovalCommitteeResolute
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

open MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
open MathlibExt.Order (StrictTotalOrder)

/-- Both voters approve candidate `0`; the second also approves candidate `1`. -/
private def oneTop : Fin 2 → Finset (Fin 3) := ![{0}, {0, 1}]

/-- The only AV committee of size one for `oneTop` is `{0}`. -/
private theorem isAVCommittee_oneTop {W : Finset (Fin 3)} (h : IsAVCommittee oneTop 1 W) :
    W = {0} := by
  obtain ⟨hcard, hmax⟩ := h
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard
  have h0 := hmax {0} (by decide)
  fin_cases c
  · rfl
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)

-- With a unique AV winner, the resolute AV committee is that winner for every tie-breaking order.
example (T : StrictTotalOrder (Finset (Fin 3))) :
    (resoluteApprovalCommittee oneTop 1 (by decide) .AV T).1 = {0} :=
  isAVCommittee_oneTop (resoluteApprovalCommittee oneTop 1 (by decide) .AV T).2.1

/-- One voter approves candidate `0` and the other candidate `1`: the two AV committees of size
one tie. -/
private def twoTie : Fin 2 → Finset (Fin 2) := ![{0}, {1}]

/-- The binary code `∑ i ∈ W, 2 ^ i` of a committee, which separates committees. -/
private def binCode (W : Finset (Fin 2)) : ℕ := ∑ i ∈ W, 2 ^ (i : ℕ)

private theorem binCode_injective : ∀ W W' : Finset (Fin 2), binCode W = binCode W' → W = W' := by
  decide

/-- The tie-breaking order preferring committees with a larger binary code, so `{1}` comes
before `{0}`. -/
private def byCode : StrictTotalOrder (Finset (Fin 2)) where
  lt W W' := binCode W' < binCode W
  irrefl _ := lt_irrefl _
  trans h h' := h'.trans h
  total {W W'} h := by
    rcases lt_trichotomy (binCode W') (binCode W) with h1 | h1 | h1
    · exact Or.inl h1
    · exact absurd (binCode_injective _ _ h1).symm h
    · exact Or.inr h1

private theorem isAVCommittee_twoTie_singleton (c : Fin 2) :
    IsAVCommittee twoTie 1 {c} := by
  refine ⟨Finset.card_singleton c, fun W' hW' => ?_⟩
  obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hW'
  fin_cases c <;> fin_cases d <;> decide

-- Both singletons win under AV, and the tie-breaking order picks `{1}`.
example : (resoluteApprovalCommittee twoTie 1 (by decide) .AV byCode).1 = {1} := by
  obtain ⟨W, hW, hleast⟩ := resoluteApprovalCommittee twoTie 1 (by decide) .AV byCode
  show W = {1}
  rcases hleast {1} (isAVCommittee_twoTie_singleton 1) with h | h
  · exact h
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hW.1
    change binCode {1} < binCode {c} at h
    fin_cases c <;> exact absurd h (by decide)

-- The same tie broken by the reverse order picks `{0}`: the selection follows the order.
example : (resoluteApprovalCommittee twoTie 1 (by decide) .AV
    { lt := fun W W' => binCode W < binCode W', irrefl := fun _ => lt_irrefl _,
      trans := fun h h' => h.trans h',
      total := fun {W W'} h => (lt_or_gt_of_ne fun e => h (binCode_injective _ _ e)) }).1 = {0} := by
  obtain ⟨W, hW, hleast⟩ := resoluteApprovalCommittee twoTie 1 (by decide) .AV
    { lt := fun W W' => binCode W < binCode W', irrefl := fun _ => lt_irrefl _,
      trans := fun h h' => h.trans h',
      total := fun {W W'} h => (lt_or_gt_of_ne fun e => h (binCode_injective _ _ e)) }
  show W = {0}
  rcases hleast {0} (isAVCommittee_twoTie_singleton 0) with h | h
  · exact h
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hW.1
    change binCode {c} < binCode {0} at h
    fin_cases c <;> exact absurd h (by decide)

-- Every rule has a winner, also for the empty committee size.
example (rule : ApprovalCommitteeRule) : ∃ W, IsApprovalCommitteeWinner twoTie 0 W rule :=
  exists_isApprovalCommitteeWinner twoTie (Nat.zero_le _) rule
