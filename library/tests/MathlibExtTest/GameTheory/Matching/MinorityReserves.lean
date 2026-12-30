/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.MinorityReservesStability
import MathlibExt.GameTheory.Matching.StableMechanism
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases

/-! # Tests for school choice with majority quotas and minority reserves

Two students and two schools with one seat each. Student `0` is a majority student and student
`1` a minority student; both schools rank student `0` above student `1`. School `1` is
unacceptable to both students.

* In `wanted`, both students want school `0`. The matching giving school `0` to the majority
  student is stable without affirmative action, so it stays stable under no reserve
  (`isStableReserves_of_isStable`); under a reserve of one seat at school `0` it is not stable, as
  the minority student claims the reserved seat. The source's printed condition (i) would let the
  majority student keep it.
* In `onlyMajority`, only the majority student wants school `0`. The majority quota `0` at school
  `0` leaves her unmatched in a matching stable under the quotas; the corresponding reserve gives a
  matching stable under the reserves that Pareto dominates it
  (`isStableReserves_or_exists_paretoDominates`).
-/

namespace MathlibExtTest.GameTheory.Matching.MinorityReserves

open Finset MathlibExt.GameTheory.Matching.CollegeAdmissions
  MathlibExt.GameTheory.Matching.MinorityReserves
  MathlibExt.GameTheory.Matching.MinorityReserves.Problem
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)

-- School `0` first, then the outside option, then school `1`.
private abbrev wantsZero : MathlibExt.Order.StrictTotalOrder (Option (Fin 2)) :=
  rankOrder (fun x => x.elim 1 ![0, 2]) (by decide)

-- Student `0` above student `1`, both above an empty seat.
private abbrev priority : MathlibExt.Order.StrictTotalOrder (Option (Fin 2)) :=
  rankOrder (fun x => x.elim 2 ![0, 1]) (by decide)

private abbrev wanted : Problem (Fin 2) (Fin 2) where
  pref _ := wantsZero
  prio _ := priority
  prio_acceptable _ s := by fin_cases s <;> decide
  cap _ := 1
  card_le_sum_cap := by decide
  minority := {1}

private abbrev onlyMajority : Problem (Fin 2) (Fin 2) where
  pref s := rankOrder
    (fun x => x.elim (if s = 0 then 1 else 0) (if s = 0 then ![0, 2] else ![1, 2]))
    (by fin_cases s <;> decide)
  prio _ := priority
  prio_acceptable _ s := by fin_cases s <;> decide
  cap _ := 1
  card_le_sum_cap := by decide
  minority := {1}

private theorem card_roster_le_one (a : Fin 2 → Option (Fin 2)) (ha : a 0 = none ∨ a 1 = none)
    (c : Fin 2) : (roster a c).card ≤ 1 := by
  refine card_le_one.2 fun s hs t ht => ?_
  rw [mem_roster] at hs ht
  fin_cases s <;> fin_cases t <;> simp_all

-- The majority student at school `0`, the minority student unmatched.
private abbrev majorityAtZero : Assignment (Fin 2) (Fin 2) wanted.cap :=
  ⟨![some 0, none], card_roster_le_one _ (Or.inr rfl)⟩

-- Both students unmatched.
private abbrev nobody : Assignment (Fin 2) (Fin 2) onlyMajority.cap :=
  ⟨fun _ => none, card_roster_le_one _ (Or.inl rfl)⟩

private theorem roster_majorityAtZero : roster majorityAtZero.assign 0 = {0} := by
  ext s; fin_cases s <;> simp [mem_roster]

-- Without affirmative action, the majority student keeps school `0`: the minority student has
-- lower priority there, and no student wants school `1`.
private theorem isStable_majorityAtZero : IsStable wanted.pref wanted.prio majorityAtZero := by
  refine ⟨fun s => ?_, fun s c _ => ?_, fun s c ⟨hpref, hcoll⟩ => ?_⟩
  · fin_cases s <;> decide
  · fin_cases s <;> fin_cases c <;> decide
  · fin_cases s <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one] at hpref hcoll
    · exact absurd hpref (by decide)
    · exact absurd hpref (by decide)
    · rcases hcoll with ⟨hv, -⟩ | ⟨t, ht, hst⟩
      · rw [roster_majorityAtZero] at hv
        exact absurd hv (by decide)
      · fin_cases t
        · exact absurd hst (by decide)
        · exact absurd ht (by decide)
    · exact absurd hpref (by decide)

-- With no reserves, the matching stays stable (Proposition 3).
example : wanted.IsStableReserves (fun _ => 0) majorityAtZero :=
  wanted.isStableReserves_of_isStable _ isStable_majorityAtZero fun _ => Nat.zero_le _

-- With one seat of school `0` reserved for minorities, the minority student, who prefers
-- school `0`, claims it: school `0` holds only a majority student, of higher priority.
example : ¬ wanted.IsStableReserves ![1, 0] majorityAtZero := by
  rintro ⟨-, h⟩
  obtain ⟨-, h⟩ := h 1 0 (by decide)
  have hR := roster_majorityAtZero
  have hm : (1 : Fin 2) ∈ wanted.minority := mem_singleton_self 1
  rcases h with ⟨-, -, h | h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · rw [hR] at h; exact absurd h (by decide)
  · rw [hR] at h; exact absurd h (by decide)
  · exact h hm
  · exact h hm

-- In contrast, the printed condition (i) only compares the two students' priorities.
example : wanted.IsStableReservesAsPrinted ⟨![1, 0], by intro c; fin_cases c <;> decide⟩
    majorityAtZero := by
  refine ⟨isStable_majorityAtZero.1, fun s c hpref => ?_⟩
  fin_cases s <;> fin_cases c
  · exact absurd hpref (by decide)
  · exact absurd hpref (by decide)
  · refine ⟨congrArg Finset.card roster_majorityAtZero, Or.inl ⟨by decide, fun t ht => ?_⟩⟩
    have ht' : t ∈ roster majorityAtZero.assign 0 := ht
    rw [roster_majorityAtZero, mem_singleton] at ht'
    subst t
    decide
  · exact absurd hpref (by decide)

-- The majority student, who wants school `0`, is unmatched under the majority quota `0` there.
private theorem isStableQuotas_nobody : onlyMajority.IsStableQuotas ![0, 1] nobody := by
  have hR : ∀ c, roster nobody.assign c = ∅ := fun c => by
    ext s; simp [mem_roster]
  refine ⟨fun c => by rw [hR]; exact Nat.zero_le _, fun s => ?_, fun s c hpref => ?_⟩
  · fin_cases s <;> decide
  · fin_cases s <;> fin_cases c
    · refine Or.inr ⟨by decide, fun t ht => by simp [hR] at ht, by rw [hR]; rfl⟩
    · exact absurd hpref (by decide)
    · exact absurd hpref (by decide)
    · exact absurd hpref (by decide)

-- Under the corresponding reserves the empty matching is not stable, so a matching stable under
-- the reserves Pareto dominates it (Theorem 1).
example : ∃ ν, onlyMajority.IsStableReserves ![1, 0] ν ∧ onlyMajority.ParetoDominates ν nobody := by
  refine (onlyMajority.isStableReserves_or_exists_paretoDominates ![0, 1] ![1, 0]
    (fun c => by fin_cases c <;> rfl) isStableQuotas_nobody).resolve_left ?_
  rintro ⟨-, h⟩
  obtain ⟨h, -⟩ := h 0 0 (by decide)
  have hR : roster nobody.assign 0 = ∅ := by ext s; simp [mem_roster]
  rw [hR] at h
  exact absurd h (by decide)

-- Deferred acceptance with minority reserves is stable under the reserves, for every profile of
-- student preferences.
example (sp : MathlibExt.GameTheory.Matching.RuralHospitals.MPrefsSingle (Fin 2) (Fin 2)) :
    { wanted with pref := sp }.IsStableReserves ![1, 0]
      (wanted.daReservesMechanism ![1, 0] (fun c => by fin_cases c <;> decide) sp) :=
  isStableReserves_daReserves _ _ _

end MathlibExtTest.GameTheory.Matching.MinorityReserves
