/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.ReserveSystems
import Mathlib.Tactic.FinCases

/-!
# Tests for reserve systems and cutoff equilibria

* One category with one reserved unit and two individuals, the first above the second above
  `none`: the matching giving the unit to the first individual satisfies the three requirements,
  and the theorem supports it by a cutoff equilibrium; the matching giving it to the second does
  not respect priorities.
* One category with no reserved unit and one individual eligible for it: the only matching leaves
  her unassigned and satisfies the three requirements, but no cutoff vector supports it, so the
  assumption that every category has a reserved unit cannot be dropped.
-/

namespace MathlibExtTest.GameTheory.Matching.ReserveSystems

open MathlibExt.GameTheory.Matching.ReserveSystems

/-! ### A priority order on `Option (Fin 2)` -/

-- The rank of an outcome: `some 0` above `some 1` above `none`.
private def rank : Option (Fin 2) → ℕ
  | some 0 => 2
  | some 1 => 1
  | none => 0

private def unrank : ℕ → Option (Fin 2)
  | 2 => some 0
  | 1 => some 1
  | _ => none

private theorem rank_injective : Function.Injective rank := by
  refine Function.LeftInverse.injective (g := unrank) fun x => ?_
  rcases x with _ | x
  · rfl
  · fin_cases x <;> rfl

-- The priority order with `some 0` above `some 1` above `none`.
private def twoPriority : PriorityOrder (Option (Fin 2)) where
  lt x y := rank y < rank x
  irrefl _ := lt_irrefl _
  trans h₁ h₂ := lt_trans h₂ h₁
  total hne := (lt_or_gt_of_ne (rank_injective.ne hne)).symm

-- One category with one reserved unit.
private def oneUnit : ReserveSystem (Fin 2) Unit where
  numUnits := 1
  reserve _ := 1
  reserve_sum := rfl
  priority _ := twoPriority

private theorem assignedCount_first :
    assignedCount (fun i : Fin 2 => if i = 0 then some () else none) () = 1 := by
  unfold assignedCount
  rw [Fintype.card_subtype]
  decide

-- Giving the unit to the first individual satisfies the three requirements.
private theorem first_requirements :
    (cutoffEquilibrium oneUnit).1.compliesWithEligibility
        (fun i : Fin 2 => if i = 0 then some () else none) ∧
      (cutoffEquilibrium oneUnit).1.isNonWasteful
        (fun i : Fin 2 => if i = 0 then some () else none) ∧
      (cutoffEquilibrium oneUnit).1.respectsPriorities
        (fun i : Fin 2 => if i = 0 then some () else none) := by
  obtain ⟨hE, hW, hP, -⟩ := (cutoffEquilibrium oneUnit).2
  rw [hE, hW, hP]
  refine ⟨fun i c h => ?_, fun i c _ _ => ?_, fun i i' c h h' => ?_⟩
  · fin_cases i
    · show rank none < rank (some 0)
      decide
    · simp at h
  · rw [assignedCount_first]
    rfl
  · have hi : i = 0 := by fin_cases i <;> simp_all
    have hi' : i' = 1 := by fin_cases i' <;> simp_all
    subst hi hi'
    change rank (some 1) < rank (some 0)
    decide

-- By the theorem, a cutoff vector supports it.
example : ∃ f, (cutoffEquilibrium oneUnit).1.isCutoffEquilibrium
    (f, fun i : Fin 2 => if i = 0 then some () else none) :=
  (exists_cutoffEquilibrium_iff oneUnit (fun _ => le_rfl) (fun _ => by
    rw [assignedCount_first]; rfl)).1 first_requirements

-- Giving the unit to the second individual does not respect priorities.
example : ¬ (cutoffEquilibrium oneUnit).1.respectsPriorities
    (fun i : Fin 2 => if i = 1 then some () else none) := by
  obtain ⟨-, -, hP, -⟩ := (cutoffEquilibrium oneUnit).2
  rw [hP]
  intro h
  have := h 1 0 () (by simp) (by simp)
  change rank (some 0) < rank (some 1) at this
  exact absurd this (by decide)

/-! ### No reserved unit -/

-- The priority order on `Option Unit` with the individual above `none`.
private def unitPriority : PriorityOrder (Option Unit) where
  lt x y := x = some () ∧ y = none
  irrefl x h := by rw [h.2] at h; exact absurd h.1 (by simp)
  trans h₁ h₂ := ⟨h₁.1, h₂.2⟩
  total {a b} hne := by
    rcases a with _ | ⟨⟨⟩⟩ <;> rcases b with _ | ⟨⟨⟩⟩
    · exact absurd rfl hne
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd rfl hne

-- One category with no reserved unit and one individual eligible for it.
private def noUnit : ReserveSystem Unit Unit where
  numUnits := 0
  reserve _ := 0
  reserve_sum := rfl
  priority _ := unitPriority

-- The only matching, leaving the individual unassigned, satisfies the three requirements.
example : (cutoffEquilibrium noUnit).1.compliesWithEligibility (fun _ => none) ∧
    (cutoffEquilibrium noUnit).1.isNonWasteful (fun _ => none) ∧
    (cutoffEquilibrium noUnit).1.respectsPriorities (fun _ => none) := by
  obtain ⟨hE, hW, hP, -⟩ := (cutoffEquilibrium noUnit).2
  rw [hE, hW, hP]
  refine ⟨fun _ _ h => absurd h (by simp), fun _ _ _ _ => ?_, fun _ _ _ h => absurd h (by simp)⟩
  unfold assignedCount
  rw [Fintype.card_subtype]
  rfl

-- No cutoff vector supports it: every cutoff puts the category in her budget set.
example : ¬ ∃ f, (cutoffEquilibrium noUnit).1.isCutoffEquilibrium (f, fun _ => none) := by
  obtain ⟨-, -, -, hEq⟩ := (cutoffEquilibrium noUnit).2
  rintro ⟨f, hf⟩
  obtain ⟨hcut, -, -, hbud, -⟩ := (hEq f _).1 hf
  have hmem : () ∈ budgetSet noUnit f () := by
    change some () = f () ∨ (some () = some () ∧ f () = none)
    rcases hcut () with h | h
    · exact Or.inr ⟨rfl, h⟩
    · exact Or.inl h.1.symm
  obtain ⟨c, hc, -⟩ := hbud () (Set.nonempty_iff_ne_empty.1 ⟨(), hmem⟩)
  exact absurd hc (by simp)

end MathlibExtTest.GameTheory.Matching.ReserveSystems
