/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.CollegeAdmissions
public import Mathlib.Data.Finset.Max

/-! Top-quota choice with one contract per student-program pair. Expanding the offer menu can
replace a chosen student with one of higher priority; choice need not preserve set inclusion. -/
@[expose] public section

namespace MathlibExt.GameTheory.Matching.CollegeAdmissions
open MathlibExt.Order
variable {S : Type*}
open Classical in
/-- Choose up to `q` of the offered students, in priority order, skipping unacceptable students. -/
noncomputable def responsiveChoice (p : StrictTotalOrder (Option S)) (q : ℕ) (t : Finset S)
    : Finset S :=
  t.filter (fun s => p.lt (some s) none ∧ (t.filter (fun a => p.lt (some a) (some s))).card < q)
open Classical in
/-- A student is chosen iff offered, acceptable, and outranked by fewer than `q` offers. -/
theorem mem_responsiveChoice (p : StrictTotalOrder (Option S)) (q : ℕ) (t : Finset S) (s : S) :
    s ∈ responsiveChoice p q t ↔ s ∈ t ∧ p.lt (some s) none ∧
      (t.filter (fun a => p.lt (some a) (some s))).card < q := by
  classical
  exact Finset.mem_filter

/-- For nested menus, an offer that survives the larger choice also survives the smaller
choice whenever it is still offered. -/
theorem responsiveChoice_substitutes (p : StrictTotalOrder (Option S)) (q : ℕ) {u t : Finset S}
    (sub : u ⊆ t) {s : S} (hu : s ∈ u) (hs : s ∈ responsiveChoice p q t) :
    s ∈ responsiveChoice p q u := by
  classical
  obtain ⟨_, acc, h⟩ := (mem_responsiveChoice _ _ _ _).mp hs
  exact (mem_responsiveChoice _ _ _ _).mpr ⟨hu,acc,
    (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans_lt h⟩

-- An offered student ranked above a chosen one is chosen too.
theorem responsiveChoice_dominates {p : StrictTotalOrder (Option S)} {q : ℕ} {t : Finset S}
    {s r : S} (hs : s ∈ responsiveChoice p q t) (hr : r ∈ t) (better : p.lt (some r) (some s)) :
    r ∈ responsiveChoice p q t := by
  classical
  obtain ⟨_,acc,h⟩ := (mem_responsiveChoice _ _ _ _).mp hs
  apply (mem_responsiveChoice _ _ _ _).mpr
  refine ⟨hr,p.trans better acc,?_⟩
  exact (Finset.card_le_card (fun a ha => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp ha).1, p.trans (Finset.mem_filter.mp ha).2 better⟩)).trans_lt h

open Classical in
private theorem rank_bound (p : StrictTotalOrder (Option S)) (t : Finset S) {r s : S}
    (hr : r ∈ t) (h : p.lt (some r) (some s)) :
    (t.filter fun a => p.lt (some a) (some r)).card < (t.filter fun a => p.lt (some a)
        (some s)).card := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset (fun a ha => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp ha).1, p.trans (Finset.mem_filter.mp ha).2 h⟩)).mpr ?_
  exact ⟨r,Finset.mem_filter.mpr ⟨hr,h⟩,fun m => p.irrefl _ (Finset.mem_filter.mp m).2⟩

open Classical in
/-- Under strict responsive priorities the number chosen is exactly the smaller of capacity
and the number of acceptable offers, even when some applicants are unacceptable. -/
theorem card_responsiveChoice (p : StrictTotalOrder (Option S)) (q : ℕ) (t : Finset S) :
    (responsiveChoice p q t).card = min q (t.filter (fun s => p.lt (some s) none)).card := by
  classical
  let good := t.filter (fun s => p.lt (some s) none)
  let rank := fun s => (t.filter (fun a => p.lt (some a) (some s))).card
  let chosen := responsiveChoice p q t
  have chosen_good : chosen ⊆ good := fun s hs =>
    let hm := (mem_responsiveChoice _ _ _ _).mp hs
    Finset.mem_filter.mpr ⟨hm.1,hm.2.1⟩
  have rank_lt_of_better {s r : S} (hr : r ∈ t) (h : p.lt (some r) (some s)) : rank r < rank s :=
    rank_bound p t hr h
  have capacity : chosen.card ≤ q := by
    have le := Finset.card_le_card_of_injOn (s := chosen) (t := Finset.range q) rank
    apply (Finset.card_range q) ▸ le
    · intro s hs; exact Finset.mem_range.mpr ((mem_responsiveChoice _ _ _ _).mp hs).2.2
    · intro r hr s hs eq
      by_contra hne
      rcases p.total (show some r ≠ some s from fun e => hne (Option.some.inj e)) with lt | lt
      · exact (rank_lt_of_better ((mem_responsiveChoice _ _ _ _).mp hr).1 lt).ne eq
      · exact (rank_lt_of_better ((mem_responsiveChoice _ _ _ _).mp hs).1 lt).ne eq.symm
  change chosen.card = min q good.card
  apply le_antisymm (le_min capacity (Finset.card_le_card chosen_good))
  by_cases all : good ⊆ chosen
  · exact (min_le_right _ _).trans (Finset.card_le_card all)
  · have missing : (good \ chosen).Nonempty := Finset.sdiff_nonempty.mpr all
    obtain ⟨s,hs,best⟩ := (good \ chosen).exists_min_image rank missing
    obtain ⟨hg,hr⟩ := Finset.mem_sdiff.mp hs
    obtain ⟨hst,acc⟩ := Finset.mem_filter.mp hg
    have rejected : q ≤ rank s := Nat.le_of_not_gt (fun h => hr
        ((mem_responsiveChoice _ _ _ _).mpr ⟨hst,acc,h⟩))
    have sub : t.filter (fun a => p.lt (some a) (some s)) ⊆ chosen := by
      intro a ha
      obtain ⟨ht,lt⟩ := Finset.mem_filter.mp ha
      by_contra notChosen
      have m : a ∈ good \ chosen := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ht,p.trans lt
          acc⟩,notChosen⟩
      exact (rank_lt_of_better ht lt).not_ge (best a m)
    exact (min_le_left _ _).trans (rejected.trans (Finset.card_le_card sub))

/-- Law of aggregate demand: enlarging an offer menu never reduces the number of contracts
chosen by a quota-responsive college. The identities of the students may change. -/
theorem responsiveChoice_lad (p : StrictTotalOrder (Option S)) (q : ℕ) {u t : Finset S} (h
    : u ⊆ t) :
    (responsiveChoice p q u).card ≤ (responsiveChoice p q t).card := by
  classical
  rw [card_responsiveChoice,card_responsiveChoice]
  exact min_le_min_left _ (Finset.card_le_card (Finset.filter_subset_filter _ h))

/-- Removing only rejected offers does not change a responsive choice. -/
theorem responsiveChoice_irc (p : StrictTotalOrder (Option S)) (q : ℕ) {u t : Finset S}
    (h₁ : responsiveChoice p q t ⊆ u) (h₂ : u ⊆ t)
        : responsiveChoice p q u = responsiveChoice p q t := by
  symm
  exact Finset.eq_of_subset_of_card_le (fun _ h => responsiveChoice_substitutes p q h₂ (h₁ h) h)
    (responsiveChoice_lad p q h₂)

end MathlibExt.GameTheory.Matching.CollegeAdmissions
