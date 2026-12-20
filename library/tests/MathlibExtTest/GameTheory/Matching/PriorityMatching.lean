/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.PriorityMatching
import MathlibExt.GameTheory.Matching.StableMechanism

/-!
# Tests for priority-based matching

One object ranks `true` first, but only `false` wants it. In the first round `true` leaves
unassigned; `false` must wait for the second round, when the object's priority passes to it.
-/

namespace MathlibExtTest.GameTheory.Matching.PriorityMatching

open MathlibExt.GameTheory.Matching.PriorityMatching
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)
open MathlibExt.GameTheory.Matching.HouseAllocation
open ControlRights (favorite_eq_some exists_favorite_eq_some)
open Function

abbrev market : Problem Bool Unit where
  pref i := rankOrder (fun x => if x.isSome = i then 1 else 0) (by revert i; decide)
  priority _ := rankOrder (fun i => if i then 0 else 1) (by decide)

def vacant : Assignment Bool Unit := ⟨fun _ => none, by simp [IsSubmatching]⟩

def give (j : Bool) : Assignment Bool Unit :=
  ⟨fun i => if i = j then some () else none, by simp [IsSubmatching]⟩

theorem vacancy_blocks : market.Blocks vacant false () :=
  ⟨by decide, Or.inl fun _ => by simp [vacant]⟩

theorem outside_blocks : market.BlockedByAgent (give true) := ⟨true, by decide⟩

-- If both want the object, the higher-priority agent can displace the lower one.
theorem occupied_blocks :
    Problem.Blocks { market with pref := fun _ => market.pref false } (give false) true () :=
  ⟨by decide, Or.inr ⟨false, rfl, by decide⟩⟩

theorem lower_priority_cannot_block : ¬ market.Blocks (give true) false () := by
  rintro ⟨_, h | ⟨j, hj, hp⟩⟩
  · exact h true rfl
  · cases j
    · contradiction
    · exact absurd hp (by decide)

theorem reassign_benefits_both : market.ParetoDominates (give false) (give true) :=
  ⟨by intro i; cases i <;> decide, false, by decide⟩

theorem inefficient : ¬ Mechanism.IsParetoEfficient (fun _ => give true) :=
  fun h => h market ⟨_, reassign_benefits_both⟩

theorem constant_strategyProof : Mechanism.IsStrategyProof (fun _ => vacant) :=
  fun p i _ => (p.pref i).irrefl _

open Classical in
noncomputable def perverse : Mechanism Bool Unit := fun p =>
  if (p.pref false).lt none (some ()) then give false else vacant

theorem profitable_misreport : ¬ Mechanism.IsStrategyProof perverse := by
  intro h
  apply h market false (market.pref true)
  have ht : (market.pref true).lt none (some ()) := by decide
  have hf : ¬ (market.pref false).lt none (some ()) := by decide
  simp only [perverse, ite_eq_right hf]
  split
  · decide
  · rename_i hn
    rw [@update_self Bool _ (fun a b => Classical.propDecidable (a = b))] at hn
    exact absurd ht hn

theorem initial_choice (i : Bool) : market.choice vacant i = (give false).val i := by
  apply Option.some.inj
  refine (exists_favorite_eq_some (market.pref i) (S := Problem.menu vacant)
    ⟨none, trivial⟩).choose_spec.symm.trans (favorite_eq_some ?_ ?_)
  · cases i <;> simp [Problem.menu, give, vacant, HouseUnmatched]
  · intro y _ hne
    cases i <;> cases y <;> simp_all [rankOrder, give]

theorem initial_departure (h : (Set.univ : Set Bool).Nonempty) :
    market.departing h vacant = {true} := by
  have ht : market.first h () = true := by
    apply Option.some.inj
    refine (exists_favorite_eq_some (market.priority ()) h).choose_spec.symm.trans
      (favorite_eq_some (Set.mem_univ _) ?_)
    intro i _ hi
    cases i <;> first | contradiction | decide
  have hp : market.pointer h vacant = fun _ => true := by
    funext i
    rw [Problem.pointer, initial_choice]
    cases i
    · exact ht
    · rfl
  rw [Problem.departing, hp, Set.univ_inter]
  apply Set.Subset.antisymm
  · exact periodicPts_subset_range.trans (by simp)
  · exact Set.singleton_subset_iff.mpr (mk_mem_periodicPts (n := 1) (by decide) rfl)

theorem second_round_assignment : topTradingCycles market = give false := by
  have h : (Set.univ : Set Bool).Nonempty := Set.univ_nonempty
  have hf : ({false} : Set Bool).Nonempty := Set.singleton_nonempty _
  have hs : market.departing hf vacant = {false} :=
    Set.Subset.antisymm Set.inter_subset_left (by
      obtain ⟨i, hi⟩ := market.departing_nonempty hf vacant
      exact Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp hi.1) ▸ hi))
  have ht : market.trade h vacant = vacant := by
    apply Subtype.ext
    funext i
    simp only [Problem.trade, initial_departure, initial_choice]
    cases i <;> simp [give, vacant]
  have hu : (Set.univ : Set Bool) \ {true} = {false} := by
    ext i; cases i <;> simp
  change market.run Set.univ vacant = _
  rw [Problem.run.eq_def, dite_eq_left h, initial_departure, ht, hu, Problem.run.eq_def,
    dite_eq_left hf, hs, Set.sdiff_self, Problem.run.eq_def, dite_eq_right (by simp)]
  apply Subtype.ext
  funext i
  simp only [Problem.trade, hs, initial_choice]
  cases i <;> simp [give, vacant]

-- With two objects, each agent prefers its namesake, but each object points to the other
-- agent. Both agents must trade in the same round, even though neither points to itself.
abbrev swapMarket : Problem Bool Bool where
  pref i := rankOrder (fun x => if x = some i then 0 else if x.isSome then 1 else 2)
    (by revert i; decide)
  priority s := rankOrder (fun i => if i = s then 1 else 0) (by revert s; decide)

theorem two_cycle (i : Bool) : (topTradingCycles swapMarket).val i = some i := by
  let μ : Assignment Bool Bool := ⟨fun _ => none, by simp [IsSubmatching]⟩
  have h : (Set.univ : Set Bool).Nonempty := Set.univ_nonempty
  have hc (j) : swapMarket.choice μ j = some j := by
    apply Option.some.inj
    refine (exists_favorite_eq_some (swapMarket.pref j) (S := Problem.menu μ)
      ⟨none, trivial⟩).choose_spec.symm.trans (favorite_eq_some ?_ ?_)
    · exact fun _ => by simp [μ]
    · intro y _ hy
      cases y <;> simp_all [rankOrder]
  have hp : swapMarket.pointer h μ = Bool.not := by
    funext j
    rw [Problem.pointer, hc]
    change swapMarket.first h j = !j
    apply Option.some.inj
    refine (exists_favorite_eq_some (swapMarket.priority j) h).choose_spec.symm.trans
      (favorite_eq_some (Set.mem_univ _) ?_)
    intro k _ hk
    cases j <;> cases k <;> first | contradiction | decide
  have hd : swapMarket.departing h μ = Set.univ := by
    rw [Problem.departing, hp, Set.univ_inter, ← injective_iff_periodicPts_eq_univ]
    decide
  change (swapMarket.run Set.univ μ).val i = _
  rw [Problem.run.eq_def, dite_eq_left h, hd, Set.sdiff_self, Problem.run.eq_def,
    dite_eq_right (by simp)]
  classical
  have hi : i ∈ swapMarket.departing h μ := by rw [hd]; exact Set.mem_univ _
  change (if i ∈ swapMarket.departing h μ then swapMarket.choice μ i else μ.val i) = some i
  rw [ite_eq_left hi, hc]

end MathlibExtTest.GameTheory.Matching.PriorityMatching
