/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.CapacityExpansion
import MathlibExt.GameTheory.Matching.StableMechanism
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Tests for capacity expansion in school choice

Two students and one school with one seat. Both students prefer the school to being unassigned,
and the school ranks student `0` above student `1`. Leaving a student unassigned costs `5`.

* Student `0` at the school and student `1` unassigned is a stable matching; the reverse matching
  is not, as student `0` and the school block it.
* With no budget, every stable matching of the instance puts student `0` at the school and leaves
  student `1` unassigned, so that matching, of total rank `6`, is optimal.
* With a budget of one seat, the expansion by one seat with both students at the school, of total
  rank `2`, is optimal; the unexpanded stable matching is feasible but not optimal.
* For a student who prefers being unassigned to the school, the school is not on the student's
  list.
-/

namespace MathlibExtTest.GameTheory.Matching.CapacityExpansion

open Finset MathlibExt.Order MathlibExt.GameTheory.Matching.RuralHospitals
  MathlibExt.GameTheory.Matching.CollegeAdmissions MathlibExt.GameTheory.Matching.CapacityExpansion
  MathlibExt.GameTheory.Matching.CapacityExpansion.SchoolChoice
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)

-- The school first, then being unassigned.
private abbrev wantsSchool : StrictTotalOrder (Option Unit) :=
  rankOrder (fun x => x.elim 1 fun _ => 0) (by decide)

-- Being unassigned first, then the school.
private abbrev wantsNothing : StrictTotalOrder (Option Unit) :=
  rankOrder (fun x => x.elim 0 fun _ => 1) (by decide)

-- Student `0` above student `1`.
private abbrev priority : StrictTotalOrder (Fin 2) := rankOrder Fin.val Fin.val_injective

-- The instance: both students want the school, which has one seat.
private abbrev Γ : SchoolChoice (Fin 2) Unit where
  pref _ := wantsSchool
  priority _ := priority
  capacity _ := 1

-- The penalty for leaving a student unassigned.
private abbrev penalty : Fin 2 → ℝ := fun _ => 5

private theorem card_roster_le_one (a : Fin 2 → Option Unit) (ha : a 0 = none ∨ a 1 = none)
    (c : Unit) : (roster a c).card ≤ 1 := by
  refine card_le_one.2 fun s hs t ht => ?_
  rw [mem_roster] at hs ht
  fin_cases s <;> fin_cases t <;> simp_all

-- Student `0` at the school, student `1` unassigned, with no expansion.
private abbrev zeroIn : Assignment (Fin 2) Unit (Γ.expand 0).capacity :=
  ⟨![some (), none], card_roster_le_one _ (Or.inr rfl)⟩

-- Student `1` at the school, student `0` unassigned.
private abbrev oneIn : Assignment (Fin 2) Unit Γ.capacity :=
  ⟨![none, some ()], card_roster_le_one _ (Or.inl rfl)⟩

-- Both students at the school, with one more seat.
private abbrev bothIn : Assignment (Fin 2) Unit (Γ.expand fun _ => 1).capacity :=
  ⟨fun _ => some (), fun c => (card_le_univ _).trans (by simp)⟩

private theorem rank_eq_one (s : Fin 2) (c : Unit) : Γ.rank s c = 1 :=
  Γ.rank_eq_one_iff.mpr fun d => by cases d; cases c; exact (Γ.pref s).irrefl _

private theorem cost_zeroIn : Γ.cost penalty zeroIn.assign = 6 := by
  simp only [cost, Fin.sum_univ_two, rank_eq_one, penalty]
  norm_num

private theorem cost_bothIn : Γ.cost penalty bothIn.assign = 2 := by
  simp only [cost, Fin.sum_univ_two, rank_eq_one]
  norm_num

-- A student who wants the school does not prefer anything to it.
private theorem not_pref_lt_school (s : Fin 2) (x : Option Unit) :
    ¬ (Γ.pref s).lt x (some ()) := by
  cases x with
  | none => change ¬ wantsSchool.lt none (some ()); decide
  | some c => cases c; exact (Γ.pref s).irrefl _

-- The school is on both students' lists, and so is being unassigned.
example : ((0 : Fin 2), some ()) ∈ Γ.feasiblePairs ∧ ((1 : Fin 2), none) ∈ Γ.feasiblePairs :=
  ⟨Γ.some_mem_feasiblePairs.mpr (by change wantsSchool.lt (some ()) none; decide),
    Γ.none_mem_feasiblePairs 1⟩

-- For a student who prefers being unassigned, the school is not on the student's list.
example : ((0 : Fin 2), some ()) ∉
    ({ Γ with pref := fun _ => wantsNothing } : SchoolChoice (Fin 2) Unit).feasiblePairs := by
  intro h
  have h' : wantsNothing.lt (some ()) none := (SchoolChoice.some_mem_feasiblePairs _).mp h
  exact absurd h' (by decide)

-- Student `0` at the school and student `1` unassigned is stable: student `1` ranks below
-- student `0` at the full school.
private theorem isStableMatching_zeroIn : (Γ.expand 0).IsStableMatching zeroIn := by
  refine ⟨Fin.forall_fin_two.mpr ⟨(Γ.expand 0).some_mem_feasiblePairs.mpr
    (by change wantsSchool.lt (some ()) none; decide), (Γ.expand 0).none_mem_feasiblePairs 1⟩,
    fun s c h => ?_⟩
  rw [blocks_iff, expand_pref, expand_priority, expand_capacity] at h
  obtain ⟨hpref, hblock⟩ := h
  cases c
  have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  rcases hs with rfl | rfl
  · exact absurd hpref (by decide)
  rcases hblock with hv | ⟨t, -, hst⟩
  · have hR : roster zeroIn.assign () = {0} := by
      ext s; fin_cases s <;> simp [mem_roster]
    rw [hR] at hv
    exact absurd hv (by decide)
  · exact absurd hst (by have := t.isLt; change ¬ 1 < t.val; omega)

-- Student `1` at the school and student `0` unassigned is not stable: student `0` ranks above
-- student `1` at the school.
example : ¬ Γ.IsStableMatching oneIn := fun h =>
  h.2 0 () (Γ.blocks_iff.mpr ⟨by decide, Or.inr ⟨1, rfl, by decide⟩⟩)

-- With no expansion, every stable matching puts student `0` at the school and leaves student `1`
-- unassigned.
private theorem assign_eq_of_isStableMatching {t : Unit → ℕ} (ht : t () = 0)
    {μ : Assignment (Fin 2) Unit (Γ.expand t).capacity} (hμ : (Γ.expand t).IsStableMatching μ) :
    μ.assign = ![some (), none] := by
  have hcap : (Γ.expand t).capacity () = 1 := by simp [ht]
  have h0 : μ.assign 0 = some () := by
    by_contra hne
    have hnone : μ.assign 0 = none := by
      cases h : μ.assign 0 with
      | none => rfl
      | some c => exact absurd (by cases c; exact h) hne
    refine hμ.2 0 () ((Γ.expand t).blocks_iff.mpr ⟨?_, ?_⟩)
    · rw [hnone, expand_pref]
      decide
    by_cases hv : (roster μ.assign ()).card < (Γ.expand t).capacity ()
    · exact Or.inl hv
    · obtain ⟨u, hu⟩ : (roster μ.assign ()).Nonempty := by
        rw [← card_pos]
        omega
      have hu' := mem_roster.mp hu
      refine Or.inr ⟨u, hu', ?_⟩
      have hu01 : u = 0 ∨ u = 1 := by fin_cases u <;> simp
      rcases hu01 with rfl | rfl
      · rw [hnone] at hu'
        exact absurd hu' (by simp)
      · rw [expand_priority]
        decide
  have h1 : μ.assign 1 = none := by
    cases h : μ.assign 1 with
    | none => rfl
    | some c =>
      have hsub : ({0, 1} : Finset (Fin 2)) ⊆ roster μ.assign () := by
        intro s hs
        rw [mem_roster]
        rcases mem_insert.mp hs with rfl | hs
        · exact h0
        · rw [mem_singleton.mp hs]
          cases c
          exact h
      have := (card_le_card hsub).trans (μ.capacity ())
      rw [hcap] at this
      exact absurd this (by decide)
  funext s
  revert s
  exact Fin.forall_fin_two.mpr ⟨h0, h1⟩

-- With no budget, the unexpanded stable matching is optimal.
example : Γ.IsOptimalExpansion 0 penalty 0 zeroIn := by
  refine ⟨⟨by simp, isStableMatching_zeroIn⟩, fun t' μ' ⟨hB, hμ'⟩ => ?_⟩
  have ht' : t' () = 0 := by simpa using hB
  rw [assign_eq_of_isStableMatching ht' hμ']

-- Both students at the school is stable once the school has a second seat.
private theorem isStableMatching_bothIn : (Γ.expand fun _ => 1).IsStableMatching bothIn := by
  refine ⟨fun s => (Γ.expand _).some_mem_feasiblePairs.mpr ?_, fun s c h => ?_⟩
  · change wantsSchool.lt (some ()) none
    decide
  · rw [blocks_iff, expand_pref] at h
    exact not_pref_lt_school s (some c) (by cases c; exact h.1)

-- With a budget of one seat, adding it and placing both students is optimal: every student's rank
-- and penalty is at least one.
example : Γ.IsOptimalExpansion 1 penalty (fun _ => 1) bothIn := by
  refine ⟨⟨by simp, isStableMatching_bothIn⟩, fun t' μ' _ => ?_⟩
  rw [cost_bothIn]
  have hterm : ∀ s, (1 : ℝ) ≤ (μ'.assign s).elim (penalty s) fun c => (Γ.rank s c : ℝ) := by
    intro s
    cases μ'.assign s with
    | none => norm_num
    | some c => simp [rank_eq_one]
  calc (2 : ℝ) = ∑ _s : Fin 2, (1 : ℝ) := by norm_num
    _ ≤ _ := Finset.sum_le_sum fun s _ => hterm s

-- With a budget of one seat, the unexpanded stable matching is feasible but not optimal.
example : Γ.IsFeasibleExpansion 1 0 zeroIn ∧ ¬ Γ.IsOptimalExpansion 1 penalty 0 zeroIn := by
  refine ⟨⟨by simp, isStableMatching_zeroIn⟩, fun ⟨_, hopt⟩ => ?_⟩
  have := hopt (fun _ => 1) bothIn ⟨by simp, isStableMatching_bothIn⟩
  rw [cost_zeroIn, cost_bothIn] at this
  norm_num at this

-- The problem has an optimal solution for every budget and penalty.
example (B : ℕ) : ∃ t μ, Γ.IsOptimalExpansion B penalty t μ :=
  Γ.exists_isOptimalExpansion B penalty

end MathlibExtTest.GameTheory.Matching.CapacityExpansion
