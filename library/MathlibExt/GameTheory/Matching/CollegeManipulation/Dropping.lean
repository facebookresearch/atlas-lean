/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.CollegeManipulation.Basic
public import MathlibExt.GameTheory.Matching.ResponsiveRuralHospitals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# Dropping strategies are exhaustive for colleges

Kojima and Pathak's Lemma 1: under any stable mechanism, whatever a college obtains by reporting
some list and quota, it obtains at least as good a set of students by keeping its true quota and
declaring unacceptable every student except the acceptable ones it obtained
(`exists_droppingStrategy_ge`).

## Main results

* `exists_droppingStrategy_ge`: the list keeping only the acceptable students a college obtains
  under some report is a dropping strategy, and the college weakly prefers its outcome.

## Implementation notes

The list keeping only the students of a set `A` (`keepOnly`) ranks them as the true list does,
above an empty seat, and every other student below it. If the report gives the college more
students than its true quota, the responsive order ranks them below the empty set, and below any
set within the quota of acceptable students. Otherwise, starting from the report's outcome with
the college keeping only `A`, unmatched students take seats at their best blocking colleges, the
college's own seats staying `A`, until no pair blocks (the potential `potential` sums, over the
seats taken, one plus the number of students the college ranks below the seat's holder). The
resulting stable matching gives the college `A`, so by the rural hospitals theorem every stable
matching for the dropping strategy gives it as many students, all from `A`.

## References

* F. Kojima and P. A. Pathak, *Incentives and stability in large two-sided matching markets*,
  American Economic Review 99(3) (2009), 608–627, Lemma 1 and Appendix B.1.1.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.CollegeAdmissions

open MathlibExt.Order RuralHospitals Finset

variable {S C : Type*}

/-! ### Keeping only some students acceptable -/

section KeepOnly

variable [DecidableEq S]

-- The class of an option for `keepOnly`: the students of `A`, then an empty seat, then the other
-- students.
def keepClass (A : Finset S) : Option S → ℕ
  | none => 1
  | some s => if s ∈ A then 0 else 2

-- The list ranking the students of `A` as `P` does, above an empty seat, and every other student
-- below it.
def keepOnly (P : StrictTotalOrder (Option S)) (A : Finset S) : StrictTotalOrder (Option S) where
  lt x y := keepClass A x < keepClass A y ∨ (keepClass A x = keepClass A y ∧ P.lt x y)
  irrefl x h := by
    rcases h with h | ⟨-, h⟩
    exacts [lt_irrefl _ h, P.irrefl _ h]
  trans := by
    rintro x y z (h | ⟨e, h⟩) (k | ⟨f, k⟩)
    · exact Or.inl (h.trans k)
    · exact Or.inl (f ▸ h)
    · exact Or.inl (e ▸ k)
    · exact Or.inr ⟨e.trans f, P.trans h k⟩
  total := by
    intro x y hne
    rcases lt_trichotomy (keepClass A x) (keepClass A y) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact (P.total hne).imp (fun k => Or.inr ⟨h, k⟩) (fun k => Or.inr ⟨h.symm, k⟩)
    · exact Or.inr (Or.inl h)

-- The list keeping only `A` finds exactly the students of `A` acceptable.
theorem keepOnly_lt_none_iff {P : StrictTotalOrder (Option S)} {A : Finset S} {s : S} :
    (keepOnly P A).lt (some s) none ↔ s ∈ A := by
  change keepClass A (some s) < 1 ∨ (keepClass A (some s) = 1 ∧ _) ↔ _
  by_cases h : s ∈ A <;> simp [keepClass, h]

-- The list keeping only `A` ranks the students of `A` as `P` does.
theorem keepOnly_lt_iff_of_mem {P : StrictTotalOrder (Option S)} {A : Finset S} {s t : S}
    (hs : s ∈ A) (ht : t ∈ A) : (keepOnly P A).lt (some s) (some t) ↔ P.lt (some s) (some t) := by
  change keepClass A (some s) < keepClass A (some t) ∨
    (keepClass A (some s) = keepClass A (some t) ∧ _) ↔ _
  simp [keepClass, hs, ht]

end KeepOnly

/-! ### Responsive orders on sets -/

section Responsive

variable [DecidableEq S] (M : ResponsiveMarket S C) (c : C)

-- A set of at most `q_c` students all acceptable to `c` is at least as good as the empty set.
private theorem empty_le_of_acceptable : ∀ B : Finset S, B.card ≤ M.quota c →
    (∀ s ∈ B, (M.collegePrefs c).lt (some s) none) → B = ∅ ∨ (M.setPrefs c).lt B ∅ := by
  intro B
  induction B using Finset.induction_on with
  | empty => exact fun _ _ => Or.inl rfl
  | insert a B ha ih =>
    intro hcard hacc
    rw [card_insert_of_notMem ha] at hcard
    have hlt : (M.setPrefs c).lt (insert a B) B :=
      (M.insert_lt_iff c B a (by omega) ha).2 (hacc a (mem_insert_self a B))
    rcases ih (by omega) (fun s hs => hacc s (mem_insert_of_mem hs)) with rfl | h
    · exact Or.inr hlt
    · exact Or.inr ((M.setPrefs c).trans hlt h)

-- Removing a student that `c` finds unacceptable from a set of at most `q_c` students improves it.
private theorem erase_lt_of_not_acceptable {D : Finset S} (hD : D.card ≤ M.quota c) {t : S}
    (ht : t ∈ D) (hacc : ¬ (M.collegePrefs c).lt (some t) none) :
    (M.setPrefs c).lt (D.erase t) D := by
  have hcard : (D.erase t).card < M.quota c := by
    rw [card_erase_of_mem ht]
    have := card_pos.2 ⟨t, ht⟩
    omega
  have h := M.insert_lt_iff c (D.erase t) t hcard (notMem_erase t D)
  rw [insert_erase ht] at h
  have hne : D.erase t ≠ D := fun e => notMem_erase t D (e.symm ▸ ht)
  exact ((M.setPrefs c).total hne).resolve_right fun hlt => hacc (h.1 hlt)

open scoped Classical in
-- Keeping only the acceptable students of a set of at most `q_c` students is at least as good.
private theorem filter_acceptable_ge : ∀ n, ∀ D : Finset S, D.card = n → D.card ≤ M.quota c →
    D.filter (fun s => (M.collegePrefs c).lt (some s) none) = D ∨
      (M.setPrefs c).lt (D.filter fun s => (M.collegePrefs c).lt (some s) none) D := by
  intro n
  induction n with
  | zero =>
    intro D hD _
    rw [card_eq_zero.1 hD]
    exact Or.inl (filter_empty _)
  | succ n ih =>
    intro D hD hq
    by_cases hall : ∀ s ∈ D, (M.collegePrefs c).lt (some s) none
    · exact Or.inl (filter_true_of_mem hall)
    · push Not at hall
      obtain ⟨t, ht, hacc⟩ := hall
      have herase := erase_lt_of_not_acceptable M c hq ht hacc
      have hfilter : (D.erase t).filter (fun s => (M.collegePrefs c).lt (some s) none) =
          D.filter fun s => (M.collegePrefs c).lt (some s) none := by
        ext s
        simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨⟨-, hs⟩, h⟩
          exact ⟨hs, h⟩
        · rintro ⟨hs, h⟩
          exact ⟨⟨fun e => hacc (e ▸ h), hs⟩, h⟩
      have hcard : (D.erase t).card = n := by rw [card_erase_of_mem ht]; omega
      right
      rcases ih (D.erase t) hcard (hcard.le.trans (by omega)) with h | h
      · rw [hfilter] at h
        rw [h]
        exact herase
      · rw [hfilter] at h
        exact (M.setPrefs c).trans h herase

end Responsive

/-! ### Rosters of updated assignments -/

section Rosters

variable [Fintype S] [DecidableEq S] [DecidableEq C]

-- Seating an unmatched student at a college adds her to its roster only.
theorem roster_update_some {a : S → Option C} {s : S} (hs : a s = none) (c d : C) :
    roster (Function.update a s (some c)) d =
      if d = c then insert s (roster a d) else roster a d := by
  ext x
  by_cases hx : x = s
  · subst hx
    split_ifs with hd <;> simp [hs, hd, Ne.symm]
  · split_ifs <;> simp [hx]

omit [DecidableEq C] in
-- Unmatching a student removes her from the rosters.
theorem roster_update_none (a : S → Option C) (t : S) (d : C) :
    roster (Function.update a t none) d = (roster a d).erase t := by
  ext x
  by_cases hx : x = t
  · subst hx
    simp
  · simp [hx]

end Rosters

/-! ### Improving a matching until no pair blocks -/

section Improvement

variable [Fintype S] [Fintype C]
variable {q : C → ℕ} {sp : MPrefsSingle S C} {cp : WPrefsSingle S C} {c : C} {A : Finset S}

-- An extreme element of a nonempty finite set under a transitive relation total on distinct
-- elements.
theorem exists_extreme_of_trans_of_total {β : Type*} (r : β → β → Prop)
    (htrans : ∀ {a b d}, r a b → r b d → r a d) (htotal : ∀ {a b}, a ≠ b → r a b ∨ r b a) :
    ∀ F : Finset β, F.Nonempty → ∃ x ∈ F, ∀ y ∈ F, y ≠ x → r x y := by
  classical
  intro F
  induction F using Finset.induction_on with
  | empty => exact fun h => absurd h (by simp)
  | insert a F ha ih =>
    intro _
    rcases F.eq_empty_or_nonempty with rfl | hF
    · exact ⟨a, mem_insert_self a ∅, fun y hy hne => absurd (mem_singleton.1 hy) hne⟩
    · obtain ⟨x, hx, hxF⟩ := ih hF
      have hax : a ≠ x := fun e => ha (e ▸ hx)
      rcases htotal hax with h | h
      · refine ⟨a, mem_insert_self a F, fun y hy hne => ?_⟩
        rcases mem_insert.1 hy with rfl | hy
        · exact absurd rfl hne
        · by_cases hyx : y = x
          · exact hyx ▸ h
          · exact htrans h (hxF y hy hyx)
      · refine ⟨x, mem_insert_of_mem hx, fun y hy hne => ?_⟩
        rcases mem_insert.1 hy with rfl | hy
        · exact h
        · exact hxF y hy hne

omit [Fintype C] in
-- Blocking, with the college's students read from its roster.
theorem blocks_iff_roster {ν : Assignment S C q} {x : S} {e : C} :
    Blocks sp cp ν x e ↔ (sp x).lt (some e) (ν.assign x) ∧
      ((roster ν.assign e).card < q e ∧ (cp e).lt (some x) none ∨
        ∃ t ∈ roster ν.assign e, (cp e).lt (some x) (some t)) := by
  simp only [Blocks, mem_roster]

-- The matchings met while improving: individually rational, with `c` holding exactly `A`, and
-- every blocking pair made of an unmatched student and a college other than `c`.
private def Good (sp : MPrefsSingle S C) (cp : WPrefsSingle S C) (c : C) (A : Finset S)
    (ν : Assignment S C q) : Prop :=
  (∀ s, ¬ (sp s).lt none (ν.assign s)) ∧ (∀ s d, ν.assign s = some d → ¬ (cp d).lt none (some s)) ∧
    roster ν.assign c = A ∧ ∀ s d, Blocks sp cp ν s d → ν.assign s = none ∧ d ≠ c

omit [Fintype C] in
-- A college that finds acceptable exactly the students it holds is in no blocking pair.
private theorem not_blocks_of_roster_eq (hA : ∀ x, (cp c).lt (some x) none ↔ x ∈ A)
    {ν : Assignment S C q} (hν : roster ν.assign c = A) (x : S) : ¬ Blocks sp cp ν x c := by
  rintro ⟨hpref, hcol⟩
  by_cases hx : x ∈ A
  · rw [← hν, mem_roster] at hx
    rw [hx] at hpref
    exact (sp x).irrefl _ hpref
  · rcases hcol with ⟨-, hacc⟩ | ⟨u, hu, hxu⟩
    · exact hx ((hA x).1 hacc)
    · have hu' : u ∈ A := hν ▸ mem_roster.2 hu
      exact hx ((hA x).1 ((cp c).trans hxu ((hA u).2 hu')))

open scoped Classical in
-- One plus the number of students that college `d` ranks below `s`.
private noncomputable def seatWeight (cp : WPrefsSingle S C) (d : C) (s : S) : ℕ :=
  1 + (univ.filter fun x => (cp d).lt (some s) (some x)).card

-- The sum, over the seats taken, of the weight of the seat's holder.
private noncomputable def potential (cp : WPrefsSingle S C) (ν : Assignment S C q) : ℕ :=
  ∑ d, ∑ s ∈ roster ν.assign d, seatWeight cp d s

open scoped Classical in
private theorem potential_le (cp : WPrefsSingle S C) (ν : Assignment S C q) :
    potential cp ν ≤ Fintype.card C * (Fintype.card S * (1 + Fintype.card S)) := by
  have hw : ∀ d s, seatWeight cp d s ≤ 1 + Fintype.card S := fun d s =>
    Nat.add_le_add_left (card_le_univ _) 1
  calc potential cp ν ≤ ∑ _d : C, Fintype.card S * (1 + Fintype.card S) := by
        refine sum_le_sum fun d _ => ?_
        calc ∑ s ∈ roster ν.assign d, seatWeight cp d s
            ≤ ∑ _s ∈ roster ν.assign d, (1 + Fintype.card S) := sum_le_sum fun s _ => hw d s
          _ = (roster ν.assign d).card * (1 + Fintype.card S) := by rw [sum_const, smul_eq_mul]
          _ ≤ Fintype.card S * (1 + Fintype.card S) :=
              Nat.mul_le_mul_right _ (card_le_univ _)
    _ = Fintype.card C * (Fintype.card S * (1 + Fintype.card S)) := by
        rw [sum_const, card_univ, smul_eq_mul]

omit [Fintype C] in
open scoped Classical in
private theorem seatWeight_lt {d : C} {s t : S} (h : (cp d).lt (some s) (some t)) :
    seatWeight cp d t < seatWeight cp d s := by
  unfold seatWeight
  refine Nat.add_lt_add_left (card_lt_card ?_) 1
  refine (ssubset_iff_of_subset fun x hx => ?_).2 ⟨t, ?_, ?_⟩
  · exact mem_filter.2 ⟨mem_univ x, (cp d).trans h (mem_filter.1 hx).2⟩
  · exact mem_filter.2 ⟨mem_univ t, h⟩
  · exact fun ht => (cp d).irrefl _ (mem_filter.1 ht).2

-- One improvement: an unmatched student `s` takes a seat at her best blocking college `d`,
-- which, if full, unmatches its least preferred student.
private theorem exists_good_step (hA : ∀ x, (cp c).lt (some x) none ↔ x ∈ A)
    {ν : Assignment S C q} (hν : Good sp cp c A ν) {s₀ : S} {d₀ : C}
    (hb : Blocks sp cp ν s₀ d₀) :
    ∃ ν' : Assignment S C q, Good sp cp c A ν' ∧ potential cp ν < potential cp ν' := by
  classical
  obtain ⟨hIRs, hIRc, hrA, hblock⟩ := hν
  have hs₀ : ν.assign s₀ = none := (hblock s₀ d₀ hb).1
  -- The best blocking college of `s₀`.
  obtain ⟨d, hdB, hdbest⟩ :=
    exists_extreme_of_trans_of_total (fun a b => (sp s₀).lt (some a) (some b))
    (fun h k => (sp s₀).trans h k) (fun hne => (sp s₀).total fun e => hne (Option.some.inj e))
    (univ.filter fun e => Blocks sp cp ν s₀ e) ⟨d₀, mem_filter.2 ⟨mem_univ _, hb⟩⟩
  have hbd : Blocks sp cp ν s₀ d := (mem_filter.1 hdB).2
  have hbest : ∀ e, Blocks sp cp ν s₀ e → e ≠ d → (sp s₀).lt (some d) (some e) :=
    fun e he hne => hdbest e (mem_filter.2 ⟨mem_univ _, he⟩) hne
  have hdc : d ≠ c := (hblock s₀ d hbd).2
  obtain ⟨hpref, hcol⟩ := hbd
  rw [hs₀] at hpref
  -- `s₀` is acceptable to `d`.
  have hacc : (cp d).lt (some s₀) none := by
    rcases hcol with ⟨-, h⟩ | ⟨u, hu, hsu⟩
    · exact h
    · exact (cp d).trans hsu (((cp d).total (Option.some_ne_none u)).resolve_right
        (hIRc u d hu))
  have hs₀R : s₀ ∉ roster ν.assign d := fun h => by
    rw [mem_roster, hs₀] at h
    exact absurd h.symm (Option.some_ne_none d)
  have hIRc' : ∀ x e, ν.assign x = some e → (cp e).lt (some x) none := fun x e h =>
    ((cp e).total (Option.some_ne_none x)).resolve_right (hIRc x e h)
  by_cases hroom : (roster ν.assign d).card < q d
  · -- `d` has a vacant seat, which `s₀` takes.
    set a' := Function.update ν.assign s₀ (some d) with ha'
    have hroster : ∀ e, roster a' e =
        if e = d then insert s₀ (roster ν.assign e) else roster ν.assign e :=
      roster_update_some hs₀ d
    have hcap : ∀ e, (roster a' e).card ≤ q e := by
      intro e
      rw [hroster]
      split_ifs with he
      · subst he
        rw [card_insert_of_notMem hs₀R]
        omega
      · exact ν.capacity e
    let ν' : Assignment S C q := ⟨a', hcap⟩
    have ha's : a' s₀ = some d := by rw [ha', Function.update_self]
    have ha'x : ∀ x, x ≠ s₀ → a' x = ν.assign x := fun x hx => by
      rw [ha', Function.update_of_ne hx]
    have hrc : roster ν'.assign c = A := by
      change roster a' c = A
      rw [hroster, ite_eq_right (fun h => hdc h.symm)]
      exact hrA
    refine ⟨ν', ⟨fun x => ?_, fun x e hxe => ?_, hrc, fun x e hb => ?_⟩, ?_⟩
    · change ¬ (sp x).lt none (a' x)
      by_cases hx : x = s₀
      · subst hx
        rw [ha's]
        exact fun h => (sp x).irrefl _ ((sp x).trans h hpref)
      · rw [ha'x x hx]
        exact hIRs x
    · change a' x = some e at hxe
      by_cases hx : x = s₀
      · subst hx
        rw [ha's] at hxe
        cases Option.some.inj hxe
        exact fun h => (cp d).irrefl _ ((cp d).trans h hacc)
      · rw [ha'x x hx] at hxe
        exact hIRc x e hxe
    · have hec : e ≠ c := by
        rintro rfl
        exact not_blocks_of_roster_eq hA hrc x hb
      refine ⟨?_, hec⟩
      by_contra hxm
      rw [blocks_iff_roster] at hb
      obtain ⟨hxpref, hxcol⟩ := hb
      change (sp x).lt (some e) (a' x) at hxpref
      change (roster a' e).card < q e ∧ _ ∨ ∃ t ∈ roster a' e, _ at hxcol
      by_cases hx : x = s₀
      · subst hx
        rw [ha's] at hxpref
        have hed : e ≠ d := fun h => (sp x).irrefl _ (h ▸ hxpref)
        rw [hroster, ite_eq_right hed] at hxcol
        have hbν : Blocks sp cp ν x e :=
          blocks_iff_roster.2 ⟨by rw [hs₀]; exact (sp x).trans hxpref hpref, hxcol⟩
        exact (sp x).irrefl _ ((sp x).trans hxpref (hbest e hbν hed))
      · have hxa : a' x = ν.assign x := ha'x x hx
        apply hxm
        change a' x = none
        rw [hxa]
        refine (hblock x e (blocks_iff_roster.2 ⟨by rwa [hxa] at hxpref, ?_⟩)).1
        by_cases hed : e = d
        · subst hed
          refine Or.inl ⟨hroom, ?_⟩
          rw [hroster, ite_eq_left rfl] at hxcol
          rcases hxcol with ⟨-, h⟩ | ⟨t, ht, hxt⟩
          · exact h
          · rcases mem_insert.1 ht with rfl | ht
            · exact (cp e).trans hxt hacc
            · exact (cp e).trans hxt (hIRc' t e (mem_roster.1 ht))
        · rwa [hroster, ite_eq_right hed] at hxcol
    · unfold potential
      refine sum_lt_sum (fun e _ => ?_) ⟨d, mem_univ d, ?_⟩
      · change ∑ s ∈ roster ν.assign e, seatWeight cp e s ≤ ∑ s ∈ roster a' e, seatWeight cp e s
        rw [hroster]
        split_ifs with he
        · subst he
          rw [sum_insert hs₀R]
          omega
        · exact le_rfl
      · change ∑ s ∈ roster ν.assign d, seatWeight cp d s < ∑ s ∈ roster a' d, seatWeight cp d s
        rw [hroster, ite_eq_left rfl, sum_insert hs₀R]
        have : 0 < seatWeight cp d s₀ := by unfold seatWeight; omega
        omega
  · -- `d` is full: `s₀` replaces its least preferred student `t`.
    have hfull : (roster ν.assign d).card = q d := le_antisymm (ν.capacity d) (not_lt.1 hroom)
    obtain ⟨u, hu, hsu⟩ : ∃ u, ν.assign u = some d ∧ (cp d).lt (some s₀) (some u) := by
      rcases hcol with ⟨h, -⟩ | h
      · exact absurd h hroom
      · exact h
    obtain ⟨t, ht, htleast⟩ :=
      exists_extreme_of_trans_of_total (fun a b => (cp d).lt (some b) (some a))
      (fun h k => (cp d).trans k h)
      (fun hne => ((cp d).total fun e => hne (Option.some.inj e)).symm)
      (roster ν.assign d) ⟨u, mem_roster.2 hu⟩
    have hst : (cp d).lt (some s₀) (some t) := by
      by_cases hut : u = t
      · exact hut ▸ hsu
      · exact (cp d).trans hsu (htleast u (mem_roster.2 hu) hut)
    have ht' : ν.assign t = some d := mem_roster.1 ht
    have hts : t ≠ s₀ := fun h => by
      rw [h, hs₀] at ht'
      exact absurd ht'.symm (Option.some_ne_none d)
    set a₁ := Function.update ν.assign t none with ha₁
    have ha₁s : a₁ s₀ = none := by rw [ha₁, Function.update_of_ne (Ne.symm hts), hs₀]
    set a' := Function.update a₁ s₀ (some d) with ha'
    have hroster₁ : ∀ e, roster a₁ e = (roster ν.assign e).erase t := roster_update_none _ t
    have hrosterE : ∀ e, e ≠ d → roster a' e = roster ν.assign e := fun e he => by
      rw [roster_update_some ha₁s d, ite_eq_right he, hroster₁, erase_eq_of_notMem]
      rw [mem_roster, ht']
      exact fun h => he (Option.some.inj h).symm
    have hrosterD : roster a' d = insert s₀ ((roster ν.assign d).erase t) := by
      rw [roster_update_some ha₁s d, ite_eq_left rfl, hroster₁]
    have hs₀R' : s₀ ∉ (roster ν.assign d).erase t := fun h => hs₀R (mem_of_mem_erase h)
    have hcardD : (roster a' d).card = q d := by
      rw [hrosterD, card_insert_of_notMem hs₀R', card_erase_of_mem ht]
      have := card_pos.2 ⟨t, ht⟩
      omega
    have hcap : ∀ e, (roster a' e).card ≤ q e := by
      intro e
      by_cases he : e = d
      · subst he
        exact hcardD.le
      · rw [hrosterE e he]
        exact ν.capacity e
    let ν' : Assignment S C q := ⟨a', hcap⟩
    have ha's : a' s₀ = some d := by rw [ha', Function.update_self]
    have ha't : a' t = none := by rw [ha', Function.update_of_ne hts, ha₁, Function.update_self]
    have ha'x : ∀ x, x ≠ s₀ → x ≠ t → a' x = ν.assign x := fun x hx hxt => by
      rw [ha', Function.update_of_ne hx, ha₁, Function.update_of_ne hxt]
    have hrc : roster ν'.assign c = A := by
      change roster a' c = A
      rw [hrosterE c (fun h => hdc h.symm)]
      exact hrA
    refine ⟨ν', ⟨fun x => ?_, fun x e hxe => ?_, hrc, fun x e hb => ?_⟩, ?_⟩
    · change ¬ (sp x).lt none (a' x)
      by_cases hx : x = s₀
      · subst hx
        rw [ha's]
        exact fun h => (sp x).irrefl _ ((sp x).trans h hpref)
      · by_cases hxt : x = t
        · subst hxt
          rw [ha't]
          exact (sp x).irrefl _
        · rw [ha'x x hx hxt]
          exact hIRs x
    · change a' x = some e at hxe
      by_cases hx : x = s₀
      · subst hx
        rw [ha's] at hxe
        cases Option.some.inj hxe
        exact fun h => (cp d).irrefl _ ((cp d).trans h hacc)
      · by_cases hxt : x = t
        · subst hxt
          rw [ha't] at hxe
          exact absurd hxe.symm (Option.some_ne_none e)
        · rw [ha'x x hx hxt] at hxe
          exact hIRc x e hxe
    · have hec : e ≠ c := by
        rintro rfl
        exact not_blocks_of_roster_eq hA hrc x hb
      refine ⟨?_, hec⟩
      by_contra hxm
      rw [blocks_iff_roster] at hb
      obtain ⟨hxpref, hxcol⟩ := hb
      change (sp x).lt (some e) (a' x) at hxpref
      change (roster a' e).card < q e ∧ _ ∨ ∃ t ∈ roster a' e, _ at hxcol
      by_cases hx : x = s₀
      · subst hx
        rw [ha's] at hxpref
        have hed : e ≠ d := fun h => (sp x).irrefl _ (h ▸ hxpref)
        rw [hrosterE e hed] at hxcol
        have hbν : Blocks sp cp ν x e :=
          blocks_iff_roster.2 ⟨by rw [hs₀]; exact (sp x).trans hxpref hpref, hxcol⟩
        exact (sp x).irrefl _ ((sp x).trans hxpref (hbest e hbν hed))
      · have hxt : x ≠ t := fun h => hxm (by subst h; exact ha't)
        have hxa : a' x = ν.assign x := ha'x x hx hxt
        apply hxm
        change a' x = none
        rw [hxa]
        refine (hblock x e (blocks_iff_roster.2 ⟨by rwa [hxa] at hxpref, ?_⟩)).1
        by_cases hed : e = d
        · subst hed
          rw [hcardD] at hxcol
          rcases hxcol with ⟨h, -⟩ | ⟨t', ht'', hxt'⟩
          · exact absurd h (lt_irrefl _)
          · right
            rw [hrosterD] at ht''
            rcases mem_insert.1 ht'' with rfl | ht''
            · exact ⟨t, ht, (cp e).trans hxt' hst⟩
            · exact ⟨t', mem_of_mem_erase ht'', hxt'⟩
        · rwa [hrosterE e hed] at hxcol
    · unfold potential
      refine sum_lt_sum (fun e _ => ?_) ⟨d, mem_univ d, ?_⟩
      · change ∑ s ∈ roster ν.assign e, seatWeight cp e s ≤ ∑ s ∈ roster a' e, seatWeight cp e s
        by_cases he : e = d
        · subst he
          rw [hrosterD, sum_insert hs₀R', ← sum_erase_add _ _ ht]
          have := seatWeight_lt hst
          omega
        · rw [hrosterE e he]
      · change ∑ s ∈ roster ν.assign d, seatWeight cp d s < ∑ s ∈ roster a' d, seatWeight cp d s
        rw [hrosterD, sum_insert hs₀R', ← sum_erase_add _ _ ht]
        have := seatWeight_lt hst
        omega

-- Improving step by step ends at a stable matching in which `c` holds exactly `A`.
private theorem exists_isStable_of_good (hA : ∀ x, (cp c).lt (some x) none ↔ x ∈ A) :
    ∀ n, ∀ ν : Assignment S C q,
      Fintype.card C * (Fintype.card S * (1 + Fintype.card S)) - potential cp ν = n →
      Good sp cp c A ν → ∃ ν' : Assignment S C q, IsStable sp cp ν' ∧ roster ν'.assign c = A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ν hn hν
    by_cases hb : ∃ s d, Blocks sp cp ν s d
    · obtain ⟨s, d, hsd⟩ := hb
      obtain ⟨ν', hν', hlt⟩ := exists_good_step hA hν hsd
      have hle := potential_le cp ν'
      exact ih _ (by omega) ν' rfl hν'
    · push Not at hb
      exact ⟨ν, ⟨hν.1, hν.2.1, hb⟩, hν.2.2.1⟩

omit [Fintype C] in
open scoped Classical in
-- The report's outcome with `c` keeping only the students of `A`, which it finds acceptable
-- under its true list, is a starting point of the improvement for the dropping strategy.
private theorem exists_good_initial [DecidableEq S] [DecidableEq C] {k : ℕ}
    {P : StrictTotalOrder (Option S)}
    {μ : Assignment S C (Function.update q c k)}
    (hμ : IsStable sp (Function.update cp c P) μ)
    (hAμ : A = (roster μ.assign c).filter fun s => (cp c).lt (some s) none)
    (hcard : A.card ≤ q c) :
    ∃ ν : Assignment S C q, Good sp (Function.update cp c (keepOnly (cp c) A)) c A ν := by
  set a : S → Option C := fun x => if μ.assign x = some c ∧ x ∉ A then none else μ.assign x
    with ha
  have hmemA : ∀ x, x ∈ A ↔ μ.assign x = some c ∧ (cp c).lt (some x) none := fun x => by
    rw [hAμ, mem_filter, mem_roster]
  have hrc : roster a c = A := by
    ext x
    rw [mem_roster, ha]
    dsimp only
    split_ifs with h
    · exact ⟨fun e => by simp at e, fun hx => absurd hx h.2⟩
    · constructor
      · intro hx
        by_contra hxA
        exact h ⟨hx, hxA⟩
      · intro hx
        exact ((hmemA x).1 hx).1
  have hre : ∀ e, e ≠ c → roster a e = roster μ.assign e := fun e he => by
    ext x
    rw [mem_roster, mem_roster, ha]
    dsimp only
    split_ifs with h
    · rw [h.1]
      exact ⟨fun e' => by simp at e', fun e' => he (Option.some.inj e').symm⟩
    · exact Iff.rfl
  have hcap : ∀ e, (roster a e).card ≤ q e := by
    intro e
    by_cases he : e = c
    · subst he
      rw [hrc]
      exact hcard
    · rw [hre e he]
      have := μ.capacity e
      rwa [Function.update_of_ne he] at this
  have hax : ∀ x, a x ≠ none → a x = μ.assign x := fun x hx => by
    rw [ha] at hx ⊢
    dsimp only at hx ⊢
    split_ifs at hx ⊢ with h
    · exact absurd rfl hx
    · rfl
  have hA : ∀ x, (Function.update cp c (keepOnly (cp c) A) c).lt (some x) none ↔ x ∈ A :=
    fun x => by rw [Function.update_self]; exact keepOnly_lt_none_iff
  let ν : Assignment S C q := ⟨a, hcap⟩
  have hνc : roster ν.assign c = A := hrc
  refine ⟨ν, fun x => ?_, fun x e hxe => ?_, hνc, fun x e hb => ?_⟩
  · change ¬ (sp x).lt none (a x)
    by_cases hx : a x = none
    · rw [hx]
      exact (sp x).irrefl _
    · rw [hax x hx]
      exact hμ.1 x
  · change a x = some e at hxe
    have hxe' : μ.assign x = some e := by
      rw [← hax x (by rw [hxe]; exact Option.some_ne_none e)]
      exact hxe
    by_cases he : e = c
    · subst he
      have hxA : x ∈ A := hrc ▸ mem_roster.2 hxe
      intro h
      exact (Function.update cp e (keepOnly (cp e) A) e).irrefl _
        ((Function.update cp e (keepOnly (cp e) A) e).trans h ((hA x).2 hxA))
    · rw [Function.update_of_ne he]
      have := hμ.2.1 x e hxe'
      rwa [Function.update_of_ne he] at this
  · have hec : e ≠ c := by
      rintro rfl
      exact not_blocks_of_roster_eq hA hνc x hb
    refine ⟨?_, hec⟩
    by_contra hxm
    have hxa : a x = μ.assign x := hax x hxm
    rw [blocks_iff_roster] at hb
    obtain ⟨hxpref, hxcol⟩ := hb
    change (sp x).lt (some e) (a x) at hxpref
    change (roster a e).card < q e ∧ _ ∨ ∃ t ∈ roster a e, _ at hxcol
    rw [hre e hec, Function.update_of_ne hec] at hxcol
    refine hμ.2.2 x e (blocks_iff_roster.2 ⟨by rwa [hxa] at hxpref, ?_⟩)
    rw [Function.update_of_ne hec, Function.update_of_ne hec]
    exact hxcol

end Improvement

/-! ### The lemma -/

open scoped Classical in
/-- **Dropping strategies are exhaustive for colleges.** Let `φ` be a stable mechanism for
college-admissions markets with responsive preferences, `(P, q)` the true lists and quotas, and
`μ` the outcome of `φ` when college `c` reports some list `P̃_c` and quota `q̃_c`, all the others
reporting truthfully. Let `P'_c` list the students of `A = {s ∈ μ(c) : s P_c ∅}` in their order
under `P_c` and declare every other student unacceptable. Then `(P'_c, q_c)` is a dropping
strategy, and `c` weakly prefers, under its order on sets of students, the set of students `φ`
assigns it when it reports `(P'_c, q_c)` to `μ(c)`. So if `c` gains from reporting `(P̃_c, q̃_c)`,
it gains from the dropping strategy `(P'_c, q_c)`.

Source: F. Kojima and P. A. Pathak, "Incentives and stability in large two-sided matching
markets", American Economic Review 99(3) (2009), 608–627 (read in the published article posted by
MIT Economics, and its online appendix on the American Economic Association site), Lemma 1
(Section I.C) and its proof in Appendix B.1.1; the case of an outcome above the true quota, which
the source's proof does not cover, is derived here, by responsiveness. -/
theorem exists_droppingStrategy_ge [Fintype S] [DecidableEq S] [Finite C] [DecidableEq C]
    (M : ResponsiveMarket S C) {φ : Mechanism S C} (hφ : IsStableMechanism φ) (c : C)
    (P : StrictTotalOrder (Option S)) (k : ℕ) :
    let μ := φ (Function.update M.quota c k) M.studentPrefs (Function.update M.collegePrefs c P)
    let A := (roster μ.assign c).filter fun s => (M.collegePrefs c).lt (some s) none
    M.IsDroppingStrategy c (keepOnly (M.collegePrefs c) A) ∧
      ¬ (M.setPrefs c).lt (roster μ.assign c)
        (roster (φ M.quota M.studentPrefs
          (Function.update M.collegePrefs c (keepOnly (M.collegePrefs c) A))).assign c) ∧
      (M.GainsFrom φ c P k → M.GainsFrom φ c (keepOnly (M.collegePrefs c) A) (M.quota c)) := by
  intro μ A
  have := Fintype.ofFinite C
  set cp' := Function.update M.collegePrefs c (keepOnly (M.collegePrefs c) A) with hcp'
  have hμ : IsStable M.studentPrefs (Function.update M.collegePrefs c P) μ := hφ _ _ _
  have hA : ∀ x, (cp' c).lt (some x) none ↔ x ∈ A :=
    fun x => by rw [hcp', Function.update_self]; exact keepOnly_lt_none_iff
  have hAacc : ∀ x ∈ A, (M.collegePrefs c).lt (some x) none := fun x hx => (mem_filter.1 hx).2
  set φ' := φ M.quota M.studentPrefs cp' with hφ'def
  have hφ' : IsStable M.studentPrefs cp' φ' := hφ _ _ _
  have hsub : roster φ'.assign c ⊆ A := fun x hx =>
    (hA x).1 (((cp' c).total (Option.some_ne_none x)).resolve_right
      (hφ'.2.1 x c (mem_roster.1 hx)))
  have hge : ¬ (M.setPrefs c).lt (roster μ.assign c) (roster φ'.assign c) := by
    intro hlt
    by_cases hq : (roster μ.assign c).card ≤ M.quota c
    · have hcardA : A.card ≤ M.quota c := (card_filter_le _ _).trans hq
      obtain ⟨ν₀, hν₀⟩ := exists_good_initial (sp := M.studentPrefs) hμ rfl hcardA
      obtain ⟨ν, hν, hνc⟩ := exists_isStable_of_good hA _ ν₀ rfl hν₀
      have hφ'A : roster φ'.assign c = A :=
        eq_of_subset_of_card_le hsub (by rw [roster_card_eq_of_stable hφ' hν c, hνc])
      rw [hφ'A] at hlt
      rcases filter_acceptable_ge M c _ (roster μ.assign c) rfl hq with h | h
      · change A = roster μ.assign c at h
        rw [h] at hlt
        exact (M.setPrefs c).irrefl _ hlt
      · exact (M.setPrefs c).irrefl _ ((M.setPrefs c).trans hlt h)
    · have hover := M.lt_of_quota_lt c _ (not_le.1 hq)
      rcases empty_le_of_acceptable M c _ (φ'.capacity c)
          (fun s hs => hAacc s (hsub hs)) with h | h
      · rw [h] at hlt
        exact (M.setPrefs c).irrefl _ ((M.setPrefs c).trans hlt hover)
      · exact (M.setPrefs c).irrefl _ ((M.setPrefs c).trans ((M.setPrefs c).trans hlt h) hover)
  refine ⟨⟨fun s hs => hAacc s (keepOnly_lt_none_iff.1 hs), fun s t hs ht =>
    keepOnly_lt_iff_of_mem (keepOnly_lt_none_iff.1 hs) (keepOnly_lt_none_iff.1 ht)⟩, hge,
    fun hgain => ?_⟩
  unfold ResponsiveMarket.GainsFrom at hgain ⊢
  rw [Function.update_eq_self]
  by_cases heq : roster φ'.assign c = roster μ.assign c
  · rw [heq]
    exact hgain
  · exact (M.setPrefs c).trans (((M.setPrefs c).total heq).resolve_right hge) hgain

end MathlibExt.GameTheory.Matching.CollegeAdmissions
