/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.CollegeManipulation.Dropping
public import MathlibExt.GameTheory.Matching.CollegeManipulation.WorstOff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option

/-!
# Rejection chains

Kojima and Pathak's rejection-chains algorithm (`rejectionChains`): starting from the outcome of
the student-optimal stable mechanism and the applications made while running it, a college `c`
rejects a set of its students, and the rejected students apply down their lists, each acceptance
by a full college rejecting its least preferred student, who applies in turn; the algorithm
returns to `c` if some student would apply to `c`. If it returns to `c` for no nonempty set of
`c`'s students, then no dropping strategy of `c` is profitable
(`not_lt_of_rejectionChains_returned_eq_false`).

## Main definitions

* `rejectionChains`: the state at the end of the rejection-chains algorithm with a given input.

## Main results

* `not_lt_of_rejectionChains_returned_eq_false`: a college whose rejection chains never return
  cannot gain by dropping (Kojima and Pathak's Lemmas 2 and 3).

## Implementation notes

The algorithm's state records the matching, the applications made so far, the students of the
input not yet processed, the student applying in the current round, and whether the algorithm
has returned to `c`; each step that changes the state increases a bounded measure, so the state
no longer changes after `rcBound` steps. Along the algorithm, a college other than `c` that has
received an application from a student it does not hold finds her unacceptable, or is full of
students it prefers to her, and every student has applied to every college she prefers to her
own, except the students still to apply.

For Lemma 3, the matching at the end, `μ'`, is completed as in the source: `c` admits its best
students, under the dropping strategy, among those who prefer it to their colleges (`μ''`); then,
while some college with a vacant seat is in a blocking pair, it admits its best blocking student,
which ends at a stable matching `μ'''`. Each step is compared through domination: a set `Y`
dominates `X` when every student of `X` outside `Y` is ranked below every student of `Y`, `Y`
being full. Domination is transitive, `μ(c)` dominates `μ''(c)`, which dominates `μ'''(c)`, which
dominates the outcome of the student-optimal stable mechanism under the dropping strategy, since
colleges are worst off there; so `μ(c)` is ranked at least as high as that outcome.

## References

* F. Kojima and P. A. Pathak, *Incentives and stability in large two-sided matching markets*,
  American Economic Review 99(3) (2009), 608–627, Appendix B.1.2.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.CollegeAdmissions

open MathlibExt.Order RuralHospitals Finset
open MathlibExt.GameTheory.Matching.Contracts.Admissions

variable {S C : Type*}

/-! ### The algorithm -/

-- The state of the rejection-chains algorithm: the matching, the applications made so far, the
-- students of the input still to be rejected in turn, the student applying in the current
-- round, and whether the algorithm has returned to the college.
structure RCState (S C : Type*) where
  /-- Each student's college, or `none`. -/
  assign : S → Option C
  /-- The applications made while running the student-optimal stable mechanism and so far. -/
  applied : Finset (S × C)
  /-- The students of the input not yet processed. -/
  queue : Finset S
  /-- The student applying in the current round, if any. -/
  current : Option S
  /-- Whether some student would apply to the college. -/
  returned : Bool

-- A least element of a nonempty finite set of students under a strict order.
theorem exists_least_student (p : StrictTotalOrder (Option S)) {T : Finset S} (hT : T.Nonempty) :
    ∃ x ∈ T, ∀ y ∈ T, y ≠ x → p.lt (some y) (some x) :=
  exists_extreme_of_trans_of_total (fun a b => p.lt (some b) (some a)) (fun h k => p.trans k h)
    (fun hne => (p.total fun e => hne (Option.some.inj e)).symm) T hT

-- The `p`-least student of `T`, if `T` is nonempty.
noncomputable def leastStudent (p : StrictTotalOrder (Option S)) (T : Finset S) : Option S :=
  if h : T.Nonempty then some (exists_least_student p h).choose else none

-- `leastStudent` gives a least element exactly when the set is nonempty.
theorem leastStudent_eq_some {p : StrictTotalOrder (Option S)} {T : Finset S} {s : S}
    (h : leastStudent p T = some s) : s ∈ T ∧ ∀ y ∈ T, y ≠ s → p.lt (some y) (some s) := by
  unfold leastStudent at h
  split_ifs at h with hT
  cases Option.some.inj h
  exact (exists_least_student p hT).choose_spec

-- `leastStudent` gives nothing exactly for the empty set.
theorem leastStudent_eq_none {p : StrictTotalOrder (Option S)} {T : Finset S} :
    leastStudent p T = none ↔ T = ∅ := by
  unfold leastStudent
  split_ifs with hT
  · constructor
    · intro h
      simp at h
    · intro h
      subst h
      simp at hT
  · exact ⟨fun _ => not_nonempty_iff_eq_empty.1 hT, fun _ => rfl⟩

-- A student not ranked below an empty seat is ranked above it.
private theorem lt_none_of_not_lt {p : StrictTotalOrder (Option S)} {s : S}
    (h : ¬ p.lt none (some s)) : p.lt (some s) none :=
  (p.total (Option.some_ne_none s)).resolve_right h

section Algorithm

variable [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
variable (q : C → ℕ) (sp : MPrefsSingle S C) (cp : WPrefsSingle S C) (c : C)

-- The initial state: the outcome of the student-optimal stable mechanism with `c` rejecting its
-- students in `B`, and the applications made while running the mechanism.
noncomputable def rcInit (B : Finset S) : RCState S C where
  assign s := if s ∈ B ∩ roster (studentOptimalMechanism q sp cp).assign c then none
    else (studentOptimalMechanism q sp cp).assign s
  applied := sosmApplications q sp cp
  queue := B ∩ roster (studentOptimalMechanism q sp cp).assign c
  current := none
  returned := false

open scoped Classical in
-- Student `s` applies to her next college, if she has one.
noncomputable def rcApply (σ : RCState S C) (s : S) : RCState S C :=
  match nextCollege sp σ.applied s with
  | none => { σ with current := none }
  | some d =>
    if d = c then { σ with returned := true }
    else if (cp d).lt (some s) none ∧ (roster σ.assign d).card < q d then
      { σ with assign := Function.update σ.assign s (some d), applied := insert (s, d) σ.applied,
               current := none }
    else if (cp d).lt (some s) none ∧ ∃ t ∈ roster σ.assign d, (cp d).lt (some s) (some t) then
      match leastStudent (cp d) (roster σ.assign d) with
      | none => { σ with applied := insert (s, d) σ.applied }
      | some t =>
        { σ with assign := Function.update (Function.update σ.assign t none) s (some d),
                 applied := insert (s, d) σ.applied, current := some t }
    else { σ with applied := insert (s, d) σ.applied }

-- One step of the algorithm: start the next round with the `P_c`-least student still to be
-- processed, or let the current student apply.
noncomputable def rcStep (σ : RCState S C) : RCState S C :=
  if σ.returned then σ
  else
    match σ.current with
    | none =>
      match leastStudent (cp c) σ.queue with
      | none => σ
      | some s => { σ with queue := σ.queue.erase s, current := some s }
    | some s => rcApply q sp cp c σ s

-- A bound on the number of steps that change the state.
def rcBound (S C : Type*) [Fintype S] [Fintype C] : ℕ :=
  2 * Fintype.card (S × C) + 2 * Fintype.card S + 2

/-- **The rejection-chains algorithm.** Given lists and quotas `(P, q)`, let `μ` be the outcome
of the student-optimal stable mechanism for `(P, q)`, and let `c` be a college and `B¹_c ⊆ μ(c)`.
The rejection-chains algorithm with input `B¹_c` starts from `μ` and the applications made while
running the mechanism, and `c` rejects every student of `B¹_c`. Then, while some student of
`B¹_c` has not been processed, the `P_c`-least such student `s` starts a round: as long as `s` has
an acceptable college she has not applied to, while running the mechanism or earlier in the
algorithm, she applies to her `P_s`-best such college `c'`. If `c' = c`, the algorithm stops: it
returns to `c`. If `c'` finds `s` unacceptable, or has no vacant seat and prefers each of its
students to `s`, it rejects her and she applies again; otherwise `c'` accepts her, and if `c'` was
full, it rejects its `P_{c'}`-least student, who applies in turn, while if `c'` had a vacant seat,
the round ends. The round also ends when the applying student has applied to every college she
finds acceptable. The algorithm does not return to `c` when every student of `B¹_c` has been
processed. The state at the end records the matching, the applications made and whether the
algorithm returned to `c`; students of the input outside `μ(c)` are ignored.

Source: F. Kojima and P. A. Pathak, "Incentives and stability in large two-sided matching
markets", American Economic Review 99(3) (2009), 608–627 (read in the published article posted by
MIT Economics, and its online appendix on the American Economic Association site), Appendix
B.1.2, Algorithm 1. -/
noncomputable def rejectionChains (B : Finset S) : RCState S C :=
  (rcStep q sp cp c)^[rcBound S C + 1] (rcInit q sp cp c B)

end Algorithm

/-! ### Steps and termination -/

-- A map whose changes increase a bounded measure has reached a fixed point after one more
-- iteration than the bound.
private theorem iterate_fixed_of_measure {X : Type*} (f : X → X) (m : X → ℕ) (K : ℕ)
    (hm : ∀ x, m x ≤ K) (hinc : ∀ x, f x ≠ x → m x < m (f x)) (x : X) :
    f (f^[K + 1] x) = f^[K + 1] x := by
  have key : ∀ n, f (f^[n] x) = f^[n] x ∨ n ≤ m (f^[n] x) := by
    intro n
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · left
        rw [h, h]
      · by_cases hfix : f (f (f^[n] x)) = f (f^[n] x)
        · exact Or.inl hfix
        · right
          by_cases h' : f (f^[n] x) = f^[n] x
          · exact absurd (by rw [h', h']) hfix
          · have := hinc _ h'
            omega
  rcases key (K + 1) with h | h
  · exact h
  · have := hm (f^[K + 1] x)
    omega

section Steps

variable [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
variable {q : C → ℕ} {sp : MPrefsSingle S C} {cp : WPrefsSingle S C} {c : C}

-- Once the algorithm has returned, it stays put.
theorem rcStep_of_returned {σ : RCState S C} (h : σ.returned = true) :
    rcStep q sp cp c σ = σ := by
  simp [rcStep, h]

-- With no student applying and none left to process, the algorithm stays put.
theorem rcStep_of_queue_eq_empty {σ : RCState S C} (hr : σ.returned = false)
    (hc : σ.current = none) (hq : σ.queue = ∅) : rcStep q sp cp c σ = σ := by
  simp [rcStep, hr, hc, leastStudent_eq_none.2 hq]

-- A round starts with the `P_c`-least student still to be processed.
theorem rcStep_of_leastOf {σ : RCState S C} (hr : σ.returned = false) (hc : σ.current = none)
    {s : S} (hs : leastStudent (cp c) σ.queue = some s) :
    rcStep q sp cp c σ = { σ with queue := σ.queue.erase s, current := some s } := by
  simp [rcStep, hr, hc, hs]

-- The current student applies.
theorem rcStep_of_current {σ : RCState S C} (hr : σ.returned = false) {s : S}
    (hc : σ.current = some s) : rcStep q sp cp c σ = rcApply q sp cp c σ s := by
  simp [rcStep, hr, hc]

-- A student with no college left to apply to ends the round.
theorem rcApply_of_none {σ : RCState S C} {s : S} (h : nextCollege sp σ.applied s = none) :
    rcApply q sp cp c σ s = { σ with current := none } := by
  simp [rcApply, h]

-- A student who would apply to `c` makes the algorithm return.
theorem rcApply_of_eq {σ : RCState S C} {s : S} (h : nextCollege sp σ.applied s = some c) :
    rcApply q sp cp c σ s = { σ with returned := true } := by
  simp [rcApply, h]

-- A college with a vacant seat accepts an acceptable student.
theorem rcApply_of_vacancy {σ : RCState S C} {s : S} {d : C}
    (h : nextCollege sp σ.applied s = some d) (hd : d ≠ c) (hacc : (cp d).lt (some s) none)
    (hv : (roster σ.assign d).card < q d) :
    rcApply q sp cp c σ s =
      { σ with assign := Function.update σ.assign s (some d),
               applied := insert (s, d) σ.applied, current := none } := by
  simp [rcApply, h, hd, hacc, hv]

-- A full college that prefers the student to one of its students accepts her and rejects its
-- least preferred student.
theorem rcApply_of_full {σ : RCState S C} {s : S} {d : C}
    (h : nextCollege sp σ.applied s = some d) (hd : d ≠ c) (hacc : (cp d).lt (some s) none)
    (hv : ¬ (roster σ.assign d).card < q d)
    (hex : ∃ t ∈ roster σ.assign d, (cp d).lt (some s) (some t)) :
    ∃ t, leastStudent (cp d) (roster σ.assign d) = some t ∧
      rcApply q sp cp c σ s =
        { σ with assign := Function.update (Function.update σ.assign t none) s (some d),
                 applied := insert (s, d) σ.applied, current := some t } := by
  obtain ⟨t₀, ht₀, hst₀⟩ := hex
  have hne : leastStudent (cp d) (roster σ.assign d) ≠ none := fun e => by
    rw [leastStudent_eq_none] at e
    rw [e] at ht₀
    simp at ht₀
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hne
  refine ⟨t, ht, ?_⟩
  simp only [rcApply, h, hd, hacc, hv, ht, true_and, and_false, ite_false]
  rw [ite_eq_left ⟨hacc, t₀, ht₀, hst₀⟩]

-- Otherwise the college rejects the student.
theorem rcApply_of_reject {σ : RCState S C} {s : S} {d : C}
    (h : nextCollege sp σ.applied s = some d) (hd : d ≠ c)
    (hrej : ¬ ((cp d).lt (some s) none ∧
      ((roster σ.assign d).card < q d ∨ ∃ t ∈ roster σ.assign d, (cp d).lt (some s) (some t)))) :
    rcApply q sp cp c σ s = { σ with applied := insert (s, d) σ.applied } := by
  have h₁ : ¬ ((cp d).lt (some s) none ∧ (roster σ.assign d).card < q d) :=
    fun k => hrej ⟨k.1, Or.inl k.2⟩
  have h₂ : ¬ ((cp d).lt (some s) none ∧ ∃ t ∈ roster σ.assign d, (cp d).lt (some s) (some t)) :=
    fun k => hrej ⟨k.1, Or.inr k.2⟩
  simp only [rcApply, h, hd, ite_false]
  rw [ite_eq_right h₁, ite_eq_right h₂]

-- An application to a college other than `c` is recorded, whatever the college does.
theorem rcApply_of_some {σ : RCState S C} {s : S} {d : C}
    (h : nextCollege sp σ.applied s = some d) (hd : d ≠ c) :
    (rcApply q sp cp c σ s).applied = insert (s, d) σ.applied ∧
      (rcApply q sp cp c σ s).queue = σ.queue ∧
      (rcApply q sp cp c σ s).returned = σ.returned := by
  by_cases hv : (cp d).lt (some s) none ∧ (roster σ.assign d).card < q d
  · rw [rcApply_of_vacancy h hd hv.1 hv.2]
    exact ⟨rfl, rfl, rfl⟩
  · by_cases hf : (cp d).lt (some s) none ∧
        ∃ t ∈ roster σ.assign d, (cp d).lt (some s) (some t)
    · obtain ⟨t, -, he⟩ := rcApply_of_full h hd hf.1 (fun k => hv ⟨hf.1, k⟩) hf.2
      rw [he]
      exact ⟨rfl, rfl, rfl⟩
    · rw [rcApply_of_reject h hd fun k => k.2.elim (fun k' => hv ⟨k.1, k'⟩)
        (fun k' => hf ⟨k.1, k'⟩)]
      exact ⟨rfl, rfl, rfl⟩

-- The measure that every change of the state increases: it counts the applications, the
-- students already processed, whether a round is over, and whether the algorithm returned.
def rcMeasure (σ : RCState S C) : ℕ :=
  (if σ.returned then 1 else 0) + 2 * σ.applied.card + 2 * (Fintype.card S - σ.queue.card) +
    (if σ.current = none then 1 else 0)

omit [DecidableEq S] [DecidableEq C] in
theorem rcMeasure_le (σ : RCState S C) : rcMeasure σ ≤ rcBound S C := by
  have h₁ := card_le_univ σ.applied
  unfold rcMeasure rcBound
  split_ifs <;> omega

-- Every step that changes the state increases the measure.
theorem rcMeasure_lt (σ : RCState S C) (h : rcStep q sp cp c σ ≠ σ) :
    rcMeasure σ < rcMeasure (rcStep q sp cp c σ) := by
  have hN := card_le_univ σ.queue
  cases hr : σ.returned
  · cases hc : σ.current with
    | none =>
      cases hl : leastStudent (cp c) σ.queue with
      | none => exact absurd (rcStep_of_queue_eq_empty hr hc (leastStudent_eq_none.1 hl)) h
      | some s =>
        rw [rcStep_of_leastOf hr hc hl]
        have hs := (leastStudent_eq_some hl).1
        have hcard := card_erase_of_mem hs
        have hpos := card_pos.2 ⟨s, hs⟩
        unfold rcMeasure
        simp only [hr, hc, Bool.false_eq_true, ite_true, ite_false, reduceCtorEq]
        rw [hcard]
        omega
    | some s =>
      rw [rcStep_of_current hr hc]
      cases hn : nextCollege sp σ.applied s with
      | none =>
        rw [rcApply_of_none hn]
        unfold rcMeasure
        simp [hr, hc]
      | some d =>
        by_cases hd : d = c
        · subst hd
          rw [rcApply_of_eq hn]
          unfold rcMeasure
          simp [hr, hc]
        · obtain ⟨ha, hq, hr'⟩ := rcApply_of_some (cp := cp) (q := q) hn hd
          have hnot := (nextCollege_eq_some_iff.1 hn).1
          have hcard : (insert (s, d) σ.applied).card = σ.applied.card + 1 :=
            card_insert_of_notMem hnot
          unfold rcMeasure
          rw [ha, hq, hr', hcard, hr, hc]
          simp only [Bool.false_eq_true, ite_false, reduceCtorEq]
          split_ifs <;> omega
  · exact absurd (rcStep_of_returned hr) h

end Steps

section Final

variable [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
variable {q : C → ℕ} {sp : MPrefsSingle S C} {cp : WPrefsSingle S C} {c : C}

-- The algorithm has stopped at `rejectionChains`.
theorem rcStep_rejectionChains (B : Finset S) :
    rcStep q sp cp c (rejectionChains q sp cp c B) = rejectionChains q sp cp c B :=
  iterate_fixed_of_measure _ rcMeasure (rcBound S C) rcMeasure_le (fun σ h => rcMeasure_lt σ h) _

-- When the algorithm does not return, every round is over and every student of the input has
-- been processed.
theorem rejectionChains_done {B : Finset S}
    (hr : (rejectionChains q sp cp c B).returned = false) :
    (rejectionChains q sp cp c B).current = none ∧ (rejectionChains q sp cp c B).queue = ∅ := by
  have hfix := rcStep_rejectionChains (q := q) (sp := sp) (cp := cp) (c := c) B
  set σ := rejectionChains q sp cp c B
  cases hc : σ.current with
  | some s =>
    exfalso
    rw [rcStep_of_current hr hc] at hfix
    cases hn : nextCollege sp σ.applied s with
    | none =>
      rw [rcApply_of_none hn] at hfix
      have := congrArg RCState.current hfix
      rw [hc] at this
      exact absurd this (by simp)
    | some d =>
      by_cases hd : d = c
      · subst hd
        rw [rcApply_of_eq hn] at hfix
        have := congrArg RCState.returned hfix
        rw [hr] at this
        exact absurd this (by simp)
      · have ha := (rcApply_of_some (cp := cp) (q := q) hn hd).1
        rw [hfix] at ha
        exact (nextCollege_eq_some_iff.1 hn).1 (ha ▸ mem_insert_self _ _)
  | none =>
    refine ⟨rfl, ?_⟩
    by_contra hq
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 (fun e => hq (leastStudent_eq_none.1 e))
    rw [rcStep_of_leastOf hr hc hs] at hfix
    have := congrArg RCState.current hfix
    rw [hc] at this
    exact absurd this (by simp)

-- With an empty input, the algorithm stays at its initial state, so it does not return.
theorem rejectionChains_empty :
    (rejectionChains q sp cp c (∅ : Finset S)).returned = false := by
  have h : rcStep q sp cp c (rcInit q sp cp c ∅) = rcInit q sp cp c ∅ :=
    rcStep_of_queue_eq_empty rfl rfl (by simp [rcInit])
  unfold rejectionChains
  rw [Function.iterate_fixed h]
  rfl

end Final

/-! ### What the algorithm keeps true -/

section Invariant

variable [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
variable {q : C → ℕ} {sp : MPrefsSingle S C} {cp : WPrefsSingle S C} {c : C} {B : Finset S}

-- What every state of the algorithm with input `B` satisfies: applications go to acceptable
-- colleges, matched students have applied to their colleges and are acceptable to them, quotas
-- hold, a college other than `c` that does not hold an applicant finds her unacceptable or is
-- full of students it prefers to her, `c` holds the students of `μ(c)` outside `B` and has
-- received only the applications made while running the mechanism, the applying student and the
-- students still to be processed are unmatched, and every other student has applied to every
-- college she prefers to her own.
structure RCInv (q : C → ℕ) (sp : MPrefsSingle S C) (cp : WPrefsSingle S C) (c : C)
    (B : Finset S) (σ : RCState S C) : Prop where
  acc_applied : ∀ x ∈ σ.applied, (sp x.1).lt (some x.2) none
  applied_of_assign : ∀ s d, σ.assign s = some d → (s, d) ∈ σ.applied
  acc_assign : ∀ s d, σ.assign s = some d → (cp d).lt (some s) none
  capacity : ∀ d, (roster σ.assign d).card ≤ q d
  rejected : ∀ s d, d ≠ c → (s, d) ∈ σ.applied → σ.assign s ≠ some d →
    ¬ (cp d).lt (some s) none ∨
      ((roster σ.assign d).card = q d ∧ ∀ t ∈ roster σ.assign d, (cp d).lt (some t) (some s))
  roster_c : roster σ.assign c = roster (studentOptimalMechanism q sp cp).assign c \ B
  applied_c : ∀ s, (s, c) ∈ σ.applied → (s, c) ∈ sosmApplications q sp cp
  current_none : ∀ s, σ.current = some s → σ.assign s = none
  queue_none : ∀ s ∈ σ.queue, σ.assign s = none ∧ σ.current ≠ some s
  applied_of_lt : ∀ s, σ.current ≠ some s → s ∉ σ.queue →
    ∀ d, (sp s).lt (some d) (σ.assign s) → (s, d) ∈ σ.applied

-- The initial state satisfies the invariant.
theorem rcInv_init (B : Finset S) :
    RCInv q sp cp c (B ∩ roster (studentOptimalMechanism q sp cp).assign c)
      (rcInit q sp cp c B) := by
  set μ := studentOptimalMechanism q sp cp
  set A₀ := sosmApplications q sp cp
  set B' := B ∩ roster μ.assign c with hB'
  have hB : B' ⊆ roster μ.assign c := inter_subset_right
  have hinit : ∀ s, (rcInit q sp cp c B).assign s = if s ∈ B' then none else μ.assign s :=
    fun _ => rfl
  have hμc : ∀ s ∈ B', μ.assign s = some c := fun s hs => mem_roster.1 (hB hs)
  have hassign : ∀ s d, (rcInit q sp cp c B).assign s = some d → s ∉ B' ∧ μ.assign s = some d := by
    intro s d h
    rw [hinit] at h
    split_ifs at h with hs
    exact ⟨hs, h⟩
  have hroster : ∀ d, d ≠ c → roster (rcInit q sp cp c B).assign d = roster μ.assign d := by
    intro d hd
    ext x
    rw [mem_roster, mem_roster, hinit]
    split_ifs with hx
    · rw [hμc x hx]
      exact ⟨fun e => absurd e (by simp), fun e => absurd (Option.some.inj e) (Ne.symm hd)⟩
    · exact Iff.rfl
  have hheld : ∀ d, roster μ.assign d = heldBy q cp A₀ d := roster_studentOptimalMechanism
  refine ⟨fun x hx => acceptable_of_mem_sosmApplications hx, fun s d h => ?_, fun s d h => ?_,
    fun d => ?_, fun s d hd hs hne => ?_, ?_, fun s hs => hs, fun s h => by simp [rcInit] at h,
    fun s hs => ⟨by rw [hinit, ite_eq_left (show s ∈ B' from hs)], by simp [rcInit]⟩,
    fun s _ hsq d hd => ?_⟩
  · obtain ⟨-, h⟩ := hassign s d h
    exact mem_applicants_of_mem_heldBy (studentOptimalMechanism_assign_eq_some_iff.1 h)
  · obtain ⟨-, h⟩ := hassign s d h
    exact acceptable_of_mem_heldBy (studentOptimalMechanism_assign_eq_some_iff.1 h)
  · refine (card_le_card fun x hx => ?_).trans (μ.capacity d)
    exact mem_roster.2 (hassign x d (mem_roster.1 hx)).2
  · rw [hroster d hd, hheld]
    have hn : s ∉ heldBy q cp A₀ d := by
      intro hh
      rw [← studentOptimalMechanism_assign_eq_some_iff] at hh
      apply hne
      rw [hinit]
      split_ifs with hsB
      · rw [hμc s hsB] at hh
        exact absurd (Option.some.inj hh) (Ne.symm hd)
      · exact hh
    by_cases hacc : (cp d).lt (some s) none
    · exact Or.inr (responsiveChoice_full (mem_applicants.2 hs) hacc hn)
    · exact Or.inl hacc
  · ext x
    rw [mem_roster, mem_sdiff, mem_roster, hinit]
    split_ifs with hx
    · exact ⟨fun e => absurd e (by simp), fun h => absurd hx h.2⟩
    · exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  · change s ∉ B' at hsq
    change (sp s).lt (some d) ((rcInit q sp cp c B).assign s) at hd
    rw [hinit, ite_eq_right hsq] at hd
    cases hμs : μ.assign s with
    | none =>
      rw [hμs] at hd
      exact mem_sosmApplications_of_assign_eq_none hμs hd
    | some e =>
      rw [hμs] at hd
      exact (rejected_of_mem_sosmApplications (mem_applicants_of_mem_heldBy
        (studentOptimalMechanism_assign_eq_some_iff.1 hμs)) hd).1

-- Starting a round keeps the invariant.
theorem rcInv_start {σ : RCState S C} (hI : RCInv q sp cp c B σ) (hc : σ.current = none)
    {s : S} (hs : leastStudent (cp c) σ.queue = some s) :
    RCInv q sp cp c B { σ with queue := σ.queue.erase s, current := some s } := by
  have hsq := (leastStudent_eq_some hs).1
  refine ⟨hI.acc_applied, hI.applied_of_assign, hI.acc_assign, hI.capacity, hI.rejected,
    hI.roster_c, hI.applied_c, fun x hx => ?_, fun x hx => ?_, fun x hx hxq d hd => ?_⟩
  · have hxs : x = s := (Option.some.inj hx).symm
    rw [hxs]
    exact (hI.queue_none s hsq).1
  · obtain ⟨hxs, hxq⟩ := mem_erase.1 hx
    exact ⟨(hI.queue_none x hxq).1, fun e => hxs (Option.some.inj e).symm⟩
  · have hxs : x ≠ s := fun e => hx (e ▸ rfl)
    exact hI.applied_of_lt x (by rw [hc]; simp) (fun h => hxq (mem_erase.2 ⟨hxs, h⟩)) d hd

-- A student who has applied to every college she finds acceptable ends her round, keeping the
-- invariant.
theorem rcInv_exhausted {σ : RCState S C} (hI : RCInv q sp cp c B σ) {s : S}
    (hc : σ.current = some s) (hn : nextCollege sp σ.applied s = none) :
    RCInv q sp cp c B { σ with current := none } := by
  refine ⟨hI.acc_applied, hI.applied_of_assign, hI.acc_assign, hI.capacity, hI.rejected,
    hI.roster_c, hI.applied_c, fun x hx => by simp at hx,
    fun x hx => ⟨(hI.queue_none x hx).1, by simp⟩, fun x _ hxq d hd => ?_⟩
  by_cases hxs : x = s
  · subst hxs
    change (sp x).lt (some d) (σ.assign x) at hd
    rw [hI.current_none x hc] at hd
    exact nextCollege_eq_none_iff.1 hn d hd
  · exact hI.applied_of_lt x (by rw [hc]; exact fun e => hxs (Option.some.inj e).symm) hxq d hd

-- Returning keeps the invariant.
theorem rcInv_returned {σ : RCState S C} (hI : RCInv q sp cp c B σ) :
    RCInv q sp cp c B { σ with returned := true } :=
  ⟨hI.acc_applied, hI.applied_of_assign, hI.acc_assign, hI.capacity, hI.rejected, hI.roster_c,
    hI.applied_c, hI.current_none, hI.queue_none, hI.applied_of_lt⟩

-- A rejection keeps the invariant.
theorem rcInv_reject {σ : RCState S C} (hI : RCInv q sp cp c B σ) {s : S}
    (hc : σ.current = some s) {d : C} (hn : nextCollege sp σ.applied s = some d) (hd : d ≠ c)
    (hrej : ¬ ((cp d).lt (some s) none ∧
      ((roster σ.assign d).card < q d ∨ ∃ t ∈ roster σ.assign d, (cp d).lt (some s) (some t)))) :
    RCInv q sp cp c B { σ with applied := insert (s, d) σ.applied } := by
  have hs0 := hI.current_none s hc
  have hsd := nextCollege_eq_some_iff.1 hn
  refine ⟨fun x hx => ?_, fun x e h => mem_insert_of_mem (hI.applied_of_assign x e h),
    hI.acc_assign, hI.capacity, fun x e he hx hne => ?_, hI.roster_c, fun x hx => ?_,
    hI.current_none, hI.queue_none, fun x hxc hxq e hlt =>
      mem_insert_of_mem (hI.applied_of_lt x hxc hxq e hlt)⟩
  · rcases mem_insert.1 hx with rfl | hx
    · exact hsd.2.1
    · exact hI.acc_applied x hx
  · rcases mem_insert.1 hx with h | hx
    · rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
      by_cases hacc : (cp d).lt (some s) none
      · refine Or.inr ⟨le_antisymm (hI.capacity d) (not_lt.1 fun hv => hrej ⟨hacc, Or.inl hv⟩),
          fun t ht => ?_⟩
        have hts : t ≠ s := fun e => by
          rw [e, mem_roster, hs0] at ht
          exact absurd ht (by simp)
        exact ((cp d).total fun e => hts (Option.some.inj e)).resolve_right
          fun k => hrej ⟨hacc, Or.inr ⟨t, ht, k⟩⟩
      · exact Or.inl hacc
    · exact hI.rejected x e he hx hne
  · rcases mem_insert.1 hx with h | hx
    · exact absurd (Prod.mk.inj h).2 (Ne.symm hd)
    · exact hI.applied_c x hx

-- An acceptance by a college with a vacant seat keeps the invariant.
theorem rcInv_vacancy {σ : RCState S C} (hI : RCInv q sp cp c B σ) {s : S}
    (hc : σ.current = some s) {d : C} (hn : nextCollege sp σ.applied s = some d) (hd : d ≠ c)
    (hacc : (cp d).lt (some s) none) (hv : (roster σ.assign d).card < q d) :
    RCInv q sp cp c B
      { σ with assign := Function.update σ.assign s (some d),
               applied := insert (s, d) σ.applied, current := none } := by
  have hs0 := hI.current_none s hc
  have hsd := nextCollege_eq_some_iff.1 hn
  have hsR : s ∉ roster σ.assign d := fun h => by
    rw [mem_roster, hs0] at h
    exact absurd h (by simp)
  have hros := roster_update_some hs0 d
  have hx : ∀ x, x ≠ s → Function.update σ.assign s (some d) x = σ.assign x :=
    fun x h => Function.update_of_ne h _ _
  refine ⟨fun x hx' => ?_, fun x e h => ?_, fun x e h => ?_, fun e => ?_,
    fun x e he hxe hne => ?_, ?_, fun x hx' => ?_, fun x h => by simp at h,
    fun x hxq => ?_, fun x _ hxq e hlt => ?_⟩
  · rcases mem_insert.1 hx' with rfl | hx'
    · exact hsd.2.1
    · exact hI.acc_applied x hx'
  · by_cases hxs : x = s
    · subst hxs
      change Function.update σ.assign x (some d) x = some e at h
      rw [Function.update_self] at h
      cases Option.some.inj h
      exact mem_insert_self _ _
    · change Function.update σ.assign s (some d) x = some e at h
      rw [hx x hxs] at h
      exact mem_insert_of_mem (hI.applied_of_assign x e h)
  · by_cases hxs : x = s
    · subst hxs
      change Function.update σ.assign x (some d) x = some e at h
      rw [Function.update_self] at h
      cases Option.some.inj h
      exact hacc
    · change Function.update σ.assign s (some d) x = some e at h
      rw [hx x hxs] at h
      exact hI.acc_assign x e h
  · change (roster (Function.update σ.assign s (some d)) e).card ≤ q e
    rw [hros]
    split_ifs with hed
    · subst hed
      rw [card_insert_of_notMem hsR]
      exact hv
    · exact hI.capacity e
  · change Function.update σ.assign s (some d) x ≠ some e at hne
    change ¬(cp e).lt (some x) none ∨
      ((roster (Function.update σ.assign s (some d)) e).card = q e ∧
        ∀ t ∈ roster (Function.update σ.assign s (some d)) e, (cp e).lt (some t) (some x))
    rw [hros]
    by_cases hxs : x = s
    · subst hxs
      rw [Function.update_self] at hne
      have hed : e ≠ d := fun h => hne (h ▸ rfl)
      rw [ite_eq_right hed]
      have hxe' : (x, e) ∈ σ.applied := by
        rcases mem_insert.1 hxe with h | h
        · exact absurd (Prod.mk.inj h).2 hed
        · exact h
      exact hI.rejected x e he hxe' (by rw [hs0]; simp)
    · rw [hx x hxs] at hne
      have hxe' : (x, e) ∈ σ.applied := by
        rcases mem_insert.1 hxe with h | h
        · exact absurd (Prod.mk.inj h).1 hxs
        · exact h
      split_ifs with hed
      · subst hed
        rcases hI.rejected x e he hxe' hne with h | h
        · exact Or.inl h
        · exact absurd h.1 (ne_of_lt hv)
      · exact hI.rejected x e he hxe' hne
  · change roster (Function.update σ.assign s (some d)) c = _
    rw [hros, ite_eq_right (Ne.symm hd)]
    exact hI.roster_c
  · rcases mem_insert.1 hx' with h | hx'
    · exact absurd (Prod.mk.inj h).2 (Ne.symm hd)
    · exact hI.applied_c x hx'
  · obtain ⟨hx0, hxc⟩ := hI.queue_none x hxq
    have hxs : x ≠ s := fun e => hxc (e ▸ hc)
    exact ⟨by change Function.update σ.assign s (some d) x = none; rw [hx x hxs]; exact hx0,
      by simp⟩
  · change (sp x).lt (some e) (Function.update σ.assign s (some d) x) at hlt
    by_cases hxs : x = s
    · subst hxs
      rw [Function.update_self] at hlt
      exact mem_insert_of_mem (hsd.2.2 e hlt)
    · rw [hx x hxs] at hlt
      have hxc : σ.current ≠ some x := by
        rw [hc]
        exact fun h => hxs (Option.some.inj h).symm
      exact mem_insert_of_mem (hI.applied_of_lt x hxc hxq e hlt)

-- An acceptance by a full college, which rejects its least preferred student `t`, keeps the
-- invariant.
theorem rcInv_full {σ : RCState S C} (hI : RCInv q sp cp c B σ) {s : S}
    (hc : σ.current = some s) {d : C} (hn : nextCollege sp σ.applied s = some d) (hd : d ≠ c)
    (hacc : (cp d).lt (some s) none) (hv : ¬ (roster σ.assign d).card < q d)
    (hex : ∃ t ∈ roster σ.assign d, (cp d).lt (some s) (some t)) {t : S}
    (ht : leastStudent (cp d) (roster σ.assign d) = some t) :
    RCInv q sp cp c B
      { σ with assign := Function.update (Function.update σ.assign t none) s (some d),
               applied := insert (s, d) σ.applied, current := some t } := by
  have hs0 := hI.current_none s hc
  have hsd := nextCollege_eq_some_iff.1 hn
  obtain ⟨htR, hleast⟩ := leastStudent_eq_some ht
  have ht0 : σ.assign t = some d := mem_roster.1 htR
  have hts : t ≠ s := fun e => by
    rw [e, hs0] at ht0
    exact absurd ht0 (by simp)
  have hst : (cp d).lt (some s) (some t) := by
    obtain ⟨t₀, ht₀, hst₀⟩ := hex
    by_cases e : t₀ = t
    · exact e ▸ hst₀
    · exact (cp d).trans hst₀ (hleast t₀ ht₀ e)
  have hfull : (roster σ.assign d).card = q d := le_antisymm (hI.capacity d) (not_lt.1 hv)
  set a₁ := Function.update σ.assign t none with ha₁
  have ha₁s : a₁ s = none := by rw [ha₁, Function.update_of_ne (Ne.symm hts), hs0]
  set a' := Function.update a₁ s (some d) with ha'
  have hros₁ : ∀ e, roster a₁ e = (roster σ.assign e).erase t := roster_update_none _ t
  have hrosE : ∀ e, e ≠ d → roster a' e = roster σ.assign e := fun e he => by
    rw [roster_update_some ha₁s d, ite_eq_right he, hros₁, erase_eq_of_notMem]
    rw [mem_roster, ht0]
    exact fun h => he (Option.some.inj h).symm
  have hrosD : roster a' d = insert s ((roster σ.assign d).erase t) := by
    rw [roster_update_some ha₁s d, ite_eq_left rfl, hros₁]
  have hsR : s ∉ (roster σ.assign d).erase t := fun h => by
    rw [mem_erase, mem_roster, hs0] at h
    exact absurd h.2 (by simp)
  have ha's : a' s = some d := by rw [ha', Function.update_self]
  have ha't : a' t = none := by rw [ha', Function.update_of_ne hts, ha₁, Function.update_self]
  have ha'x : ∀ x, x ≠ s → x ≠ t → a' x = σ.assign x := fun x hxs hxt => by
    rw [ha', Function.update_of_ne hxs, ha₁, Function.update_of_ne hxt]
  have hcardD : (roster a' d).card = q d := by
    rw [hrosD, card_insert_of_notMem hsR, card_erase_of_mem htR, ← hfull]
    have := card_pos.2 ⟨t, htR⟩
    omega
  refine ⟨fun x hx' => ?_, fun x e h => ?_, fun x e h => ?_, fun e => ?_,
    fun x e he hxe hne => ?_, ?_, fun x hx' => ?_, fun x h => ?_, fun x hxq => ?_,
    fun x hxc hxq e hlt => ?_⟩
  · rcases mem_insert.1 hx' with rfl | hx'
    · exact hsd.2.1
    · exact hI.acc_applied x hx'
  · change a' x = some e at h
    by_cases hxs : x = s
    · rw [hxs, ha's] at h
      rw [hxs, ← Option.some.inj h]
      exact mem_insert_self _ _
    · by_cases hxt : x = t
      · rw [hxt, ha't] at h
        exact absurd h (by simp)
      · rw [ha'x x hxs hxt] at h
        exact mem_insert_of_mem (hI.applied_of_assign x e h)
  · change a' x = some e at h
    by_cases hxs : x = s
    · rw [hxs, ha's] at h
      rw [hxs, ← Option.some.inj h]
      exact hacc
    · by_cases hxt : x = t
      · rw [hxt, ha't] at h
        exact absurd h (by simp)
      · rw [ha'x x hxs hxt] at h
        exact hI.acc_assign x e h
  · change (roster a' e).card ≤ q e
    by_cases hed : e = d
    · rw [hed, hcardD]
    · rw [hrosE e hed]
      exact hI.capacity e
  · change a' x ≠ some e at hne
    change ¬(cp e).lt (some x) none ∨
      ((roster a' e).card = q e ∧ ∀ y ∈ roster a' e, (cp e).lt (some y) (some x))
    by_cases hxs : x = s
    · rw [hxs, ha's] at hne
      have hed : e ≠ d := fun h => hne (h ▸ rfl)
      have hxe' : (s, e) ∈ σ.applied := by
        rcases mem_insert.1 hxe with h | h
        · exact absurd (Prod.mk.inj h).2 hed
        · rw [hxs] at h
          exact h
      rw [hrosE e hed, hxs]
      exact hI.rejected s e he hxe' (by rw [hs0]; simp)
    · have hxe' : (x, e) ∈ σ.applied := by
        rcases mem_insert.1 hxe with h | h
        · exact absurd (Prod.mk.inj h).1 hxs
        · exact h
      by_cases hed : e = d
      · rw [hed]
        by_cases hxt : x = t
        · refine Or.inr ⟨hcardD, fun y hy => ?_⟩
          rw [hrosD] at hy
          rw [hxt]
          rcases mem_insert.1 hy with rfl | hy
          · exact hst
          · exact hleast y (mem_of_mem_erase hy) (ne_of_mem_erase hy)
        · have hne' : σ.assign x ≠ some d := by
            rw [← ha'x x hxs hxt, ← hed]
            exact hne
          rcases hI.rejected x d hd (hed ▸ hxe') hne' with h | h
          · exact Or.inl h
          · refine Or.inr ⟨hcardD, fun y hy => ?_⟩
            rw [hrosD] at hy
            rcases mem_insert.1 hy with rfl | hy
            · exact (cp d).trans hst (h.2 t htR)
            · exact h.2 y (mem_of_mem_erase hy)
      · rw [hrosE e hed]
        by_cases hxt : x = t
        · rw [hxt] at hxe' ⊢
          exact hI.rejected t e he hxe' (by rw [ht0]; exact fun h => hed (Option.some.inj h).symm)
        · rw [ha'x x hxs hxt] at hne
          exact hI.rejected x e he hxe' hne
  · change roster a' c = _
    rw [hrosE c (Ne.symm hd)]
    exact hI.roster_c
  · rcases mem_insert.1 hx' with h | hx'
    · exact absurd (Prod.mk.inj h).2 (Ne.symm hd)
    · exact hI.applied_c x hx'
  · change some t = some x at h
    rw [← Option.some.inj h]
    exact ha't
  · obtain ⟨hx0, hxc⟩ := hI.queue_none x hxq
    have hxs : x ≠ s := fun e => hxc (e ▸ hc)
    have hxt : x ≠ t := fun e => by
      rw [e, ht0] at hx0
      exact absurd hx0 (by simp)
    refine ⟨by change a' x = none; rw [ha'x x hxs hxt]; exact hx0, ?_⟩
    change some t ≠ some x
    exact fun h => hxt (Option.some.inj h).symm
  · change some t ≠ some x at hxc
    change (sp x).lt (some e) (a' x) at hlt
    by_cases hxs : x = s
    · rw [hxs, ha's] at hlt
      rw [hxs]
      exact mem_insert_of_mem (hsd.2.2 e hlt)
    · have hxt : x ≠ t := fun h => hxc (h ▸ rfl)
      rw [ha'x x hxs hxt] at hlt
      have hxc' : σ.current ≠ some x := by
        rw [hc]
        exact fun h => hxs (Option.some.inj h).symm
      exact mem_insert_of_mem (hI.applied_of_lt x hxc' hxq e hlt)

-- Every step keeps the invariant.
theorem rcInv_step {σ : RCState S C} (hI : RCInv q sp cp c B σ) :
    RCInv q sp cp c B (rcStep q sp cp c σ) := by
  cases hr : σ.returned
  · cases hc : σ.current with
    | none =>
      cases hl : leastStudent (cp c) σ.queue with
      | none =>
        rw [rcStep_of_queue_eq_empty hr hc (leastStudent_eq_none.1 hl)]
        exact hI
      | some s =>
        rw [rcStep_of_leastOf hr hc hl]
        exact rcInv_start hI hc hl
    | some s =>
      rw [rcStep_of_current hr hc]
      cases hn : nextCollege sp σ.applied s with
      | none =>
        rw [rcApply_of_none hn]
        exact rcInv_exhausted hI hc hn
      | some d =>
        by_cases hd : d = c
        · subst hd
          rw [rcApply_of_eq hn]
          exact rcInv_returned hI
        · by_cases hv : (cp d).lt (some s) none ∧ (roster σ.assign d).card < q d
          · rw [rcApply_of_vacancy hn hd hv.1 hv.2]
            exact rcInv_vacancy hI hc hn hd hv.1 hv.2
          · by_cases hf : (cp d).lt (some s) none ∧
                ∃ t ∈ roster σ.assign d, (cp d).lt (some s) (some t)
            · have hv' : ¬ (roster σ.assign d).card < q d := fun k => hv ⟨hf.1, k⟩
              obtain ⟨t, ht, he⟩ := rcApply_of_full hn hd hf.1 hv' hf.2
              rw [he]
              exact rcInv_full hI hc hn hd hf.1 hv' hf.2 ht
            · have hrej : ¬ ((cp d).lt (some s) none ∧ ((roster σ.assign d).card < q d ∨
                  ∃ t ∈ roster σ.assign d, (cp d).lt (some s) (some t))) := fun k =>
                k.2.elim (fun k' => hv ⟨k.1, k'⟩) (fun k' => hf ⟨k.1, k'⟩)
              rw [rcApply_of_reject hn hd hrej]
              exact rcInv_reject hI hc hn hd hrej
  · rw [rcStep_of_returned hr]
    exact hI

-- The state at the end satisfies the invariant, for the students of the input in `μ(c)`.
theorem rcInv_rejectionChains (B : Finset S) :
    RCInv q sp cp c (B ∩ roster (studentOptimalMechanism q sp cp).assign c)
      (rejectionChains q sp cp c B) := by
  unfold rejectionChains
  generalize rcBound S C + 1 = n
  induction n with
  | zero => exact rcInv_init B
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact rcInv_step ih

end Invariant

-- The matching at the end of the rejection-chains algorithm.
noncomputable def rcMatching [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
    (q : C → ℕ) (sp : MPrefsSingle S C) (cp : WPrefsSingle S C) (c : C) (B : Finset S) :
    Assignment S C q :=
  ⟨(rejectionChains q sp cp c B).assign, (rcInv_rejectionChains B).capacity⟩

/-! ### Kojima and Pathak's Lemma 2 -/

section LemmaTwo

variable [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
variable {q : C → ℕ} {sp : MPrefsSingle S C} {cp : WPrefsSingle S C} {c : C}
variable {P : StrictTotalOrder (Option S)}

open scoped Classical in
-- The students of `μ(c)` that the list `P` declares unacceptable: the input of the algorithm for
-- a dropping strategy `P` of `c`.
noncomputable def droppedStudents (q : C → ℕ) (sp : MPrefsSingle S C) (cp : WPrefsSingle S C)
    (c : C) (P : StrictTotalOrder (Option S)) : Finset S :=
  (roster (studentOptimalMechanism q sp cp).assign c).filter fun s => P.lt none (some s)

-- At the end of a run that does not return, every student has applied to every college she
-- prefers to her own.
theorem rc_applied_of_lt {B : Finset S} (hr : (rejectionChains q sp cp c B).returned = false)
    {s : S} {d : C} (h : (sp s).lt (some d) ((rejectionChains q sp cp c B).assign s)) :
    (s, d) ∈ (rejectionChains q sp cp c B).applied := by
  obtain ⟨hc, hq⟩ := rejectionChains_done hr
  exact (rcInv_rejectionChains B).applied_of_lt s (by rw [hc]; simp) (by rw [hq]; simp) d h

variable (hP : ∀ s, P.lt (some s) none → (cp c).lt (some s) none)
variable (hP' : ∀ s t, P.lt (some s) none → P.lt (some t) none →
  (P.lt (some s) (some t) ↔ (cp c).lt (some s) (some t)))
variable (hr : (rejectionChains q sp cp c (droppedStudents q sp cp c P)).returned = false)

open scoped Classical in
-- The roster of `c` at the end: the students of `μ(c)` acceptable under `P`.
theorem rc_mem_roster_c {s : S} :
    s ∈ roster (rcMatching q sp cp c (droppedStudents q sp cp c P)).assign c ↔
      s ∈ roster (studentOptimalMechanism q sp cp).assign c ∧ ¬ P.lt none (some s) := by
  have h := (rcInv_rejectionChains (q := q) (sp := sp) (cp := cp) (c := c)
    (droppedStudents q sp cp c P)).roster_c
  have hsub : droppedStudents q sp cp c P ⊆ roster (studentOptimalMechanism q sp cp).assign c :=
    filter_subset _ _
  rw [inter_eq_left.2 hsub] at h
  change s ∈ roster (rejectionChains q sp cp c (droppedStudents q sp cp c P)).assign c ↔ _
  rw [h, mem_sdiff, droppedStudents, mem_filter]
  tauto

-- Lemma 2 (1): the matching at the end is individually rational under the dropping strategy.
theorem rc_isRational :
    (∀ s, ¬ (sp s).lt none ((rcMatching q sp cp c (droppedStudents q sp cp c P)).assign s)) ∧
    ∀ s d, (rcMatching q sp cp c (droppedStudents q sp cp c P)).assign s = some d →
      ¬ (Function.update cp c P d).lt none (some s) := by
  set B := droppedStudents q sp cp c P
  have hI := rcInv_rejectionChains (q := q) (sp := sp) (cp := cp) (c := c) B
  refine ⟨fun s hlt => ?_, fun s d h hlt => ?_⟩
  · change (sp s).lt none ((rejectionChains q sp cp c B).assign s) at hlt
    cases hs : (rejectionChains q sp cp c B).assign s with
    | none =>
      rw [hs] at hlt
      exact (sp s).irrefl _ hlt
    | some d =>
      rw [hs] at hlt
      exact (sp s).irrefl _ ((sp s).trans hlt (hI.acc_applied _ (hI.applied_of_assign s d hs)))
  · by_cases hd : d = c
    · rw [hd, Function.update_self] at hlt
      rw [hd] at h
      exact (rc_mem_roster_c.1 (mem_roster.2 h)).2 hlt
    · rw [Function.update_of_ne hd] at hlt
      exact (cp d).irrefl _ ((cp d).trans hlt (hI.acc_assign s d h))

include hr in
-- Lemma 2 (2): no college other than `c` is part of a blocking pair under the dropping strategy.
theorem rc_not_blocks_of_ne {s : S} {d : C} (hd : d ≠ c) :
    ¬ Blocks sp (Function.update cp c P) (rcMatching q sp cp c (droppedStudents q sp cp c P))
      s d := by
  set B := droppedStudents q sp cp c P
  have hI := rcInv_rejectionChains (q := q) (sp := sp) (cp := cp) (c := c) B
  rw [blocks_iff_roster, Function.update_of_ne hd]
  rintro ⟨hpref, hcol⟩
  have happ := rc_applied_of_lt hr hpref
  have hne : (rejectionChains q sp cp c B).assign s ≠ some d := fun h => by
    change (sp s).lt (some d) ((rejectionChains q sp cp c B).assign s) at hpref
    rw [h] at hpref
    exact (sp s).irrefl _ hpref
  change (roster (rejectionChains q sp cp c B).assign d).card < q d ∧ _ ∨
    ∃ t ∈ roster (rejectionChains q sp cp c B).assign d, _ at hcol
  rcases hI.rejected s d hd happ hne with hacc | ⟨hfull, hbetter⟩
  · rcases hcol with ⟨-, h⟩ | ⟨t, ht, hst⟩
    · exact hacc h
    · exact hacc ((cp d).trans hst (hI.acc_assign t d (mem_roster.1 ht)))
  · rcases hcol with ⟨h, -⟩ | ⟨t, ht, hst⟩
    · exact (lt_irrefl _) (hfull ▸ h)
    · exact (cp d).irrefl _ ((cp d).trans hst (hbetter t ht))

-- A student in a blocking pair with `c` under the dropping strategy is acceptable under it.
theorem rc_acceptable_of_blocks {s : S}
    (hb : Blocks sp (Function.update cp c P) (rcMatching q sp cp c (droppedStudents q sp cp c P))
      s c) : P.lt (some s) none := by
  rw [blocks_iff_roster, Function.update_self] at hb
  rcases hb.2 with ⟨-, h⟩ | ⟨t, ht, hst⟩
  · exact h
  · exact P.trans hst (lt_none_of_not_lt (rc_mem_roster_c.1 ht).2)

include hP hr in
-- Lemma 2 (3), as the source proves it: a student in a blocking pair with `c` under the dropping
-- strategy was rejected by `c` while running the mechanism, so `c` is full in `μ` of students it
-- prefers to her.
theorem rc_lt_of_blocks {s : S}
    (hb : Blocks sp (Function.update cp c P) (rcMatching q sp cp c (droppedStudents q sp cp c P))
      s c) :
    (roster (studentOptimalMechanism q sp cp).assign c).card = q c ∧
      ∀ t ∈ roster (studentOptimalMechanism q sp cp).assign c, (cp c).lt (some t) (some s) := by
  set B := droppedStudents q sp cp c P
  have hI := rcInv_rejectionChains (q := q) (sp := sp) (cp := cp) (c := c) B
  have hsacc' := rc_acceptable_of_blocks hb
  have hpref := hb.1
  have happ := hI.applied_c s (rc_applied_of_lt hr hpref)
  have hsμ : s ∉ roster (studentOptimalMechanism q sp cp).assign c := by
    intro hs
    have hs' : s ∈ roster (rcMatching q sp cp c B).assign c :=
      rc_mem_roster_c.2 ⟨hs, fun h => P.irrefl _ (P.trans h hsacc')⟩
    rw [mem_roster.1 hs'] at hpref
    exact (sp s).irrefl _ hpref
  rw [roster_studentOptimalMechanism] at hsμ ⊢
  exact responsiveChoice_full (mem_applicants.2 happ) (hP s hsacc') hsμ

include hP hP' hr in
-- Lemma 2 (4): if `c` keeps a student at the end, it ranks each of them above a student it is in
-- a blocking pair with, under the dropping strategy.
theorem rc_lt_of_blocks' {s : S}
    (hb : Blocks sp (Function.update cp c P) (rcMatching q sp cp c (droppedStudents q sp cp c P))
      s c) :
    ∀ t ∈ roster (rcMatching q sp cp c (droppedStudents q sp cp c P)).assign c,
      P.lt (some t) (some s) := by
  intro t ht
  rw [rc_mem_roster_c] at ht
  exact (hP' t s (lt_none_of_not_lt ht.2) (rc_acceptable_of_blocks hb)).2
    ((rc_lt_of_blocks hP hr hb).2 t ht.1)

end LemmaTwo

/-! ### Completing the matching at the end: Kojima and Pathak's Lemma 3 -/

-- `Y` dominates `X` under the list `p` and quota `k`: each student of `X` outside `Y` is ranked
-- below every student of `Y`, and `Y` is then full.
private def Dominates (p : StrictTotalOrder (Option S)) (k : ℕ) (Y X : Finset S) : Prop :=
  ∀ x ∈ X, x ∉ Y → Y.card = k ∧ ∀ y ∈ Y, p.lt (some y) (some x)

-- Domination is transitive when the dominating set is within the quota.
private theorem Dominates.trans {p : StrictTotalOrder (Option S)} {k : ℕ} {X Y Z : Finset S}
    (hZY : Dominates p k Z Y) (hYX : Dominates p k Y X) (hZ : Z.card ≤ k) :
    Dominates p k Z X := by
  intro x hx hxZ
  by_cases hxY : x ∈ Y
  · exact hZY x hxY hxZ
  · obtain ⟨hYk, hYx⟩ := hYX x hx hxY
    by_cases hsub : Y ⊆ Z
    · have hYZ : Y = Z := eq_of_subset_of_card_le hsub (hZ.trans hYk.ge)
      exact ⟨hYZ ▸ hYk, fun z hz => hYx z (hYZ ▸ hz)⟩
    · obtain ⟨y₀, hy₀, hy₀Z⟩ := not_subset.1 hsub
      obtain ⟨hZk, hZy⟩ := hZY y₀ hy₀ hy₀Z
      exact ⟨hZk, fun z hz => p.trans (hZy z hz) (hYx y₀ hy₀)⟩

section Completion

variable [Fintype S]
variable {q : C → ℕ} {sp : MPrefsSingle S C} {cp : WPrefsSingle S C} {c : C}

-- Seating a student at a college adds her to its roster and removes her from the others.
theorem roster_update_some' [DecidableEq S] [DecidableEq C] (a : S → Option C) (x : S) (d e : C) :
    roster (Function.update a x (some d)) e =
      if e = d then insert x (roster a e) else (roster a e).erase x := by
  ext y
  by_cases hy : y = x
  · subst hy
    split_ifs with he <;> simp [he, Ne.symm]
  · split_ifs <;> simp [hy]

-- A matching individually rational under `cp`, in which only `c` can be in a blocking pair and
-- `c` ranks its students above each student it blocks with, becomes, once `c` admits its best
-- students among those who prefer it to their colleges up to its quota, a matching in which `c`
-- is in no blocking pair and every blocking pair involves a college with a vacant seat, of
-- students it prefers to the blocking student.
theorem exists_admit (μ' : Assignment S C q)
    (hIR : (∀ s, ¬ (sp s).lt none (μ'.assign s)) ∧
      ∀ s d, μ'.assign s = some d → ¬ (cp d).lt none (some s))
    (h₂ : ∀ s d, d ≠ c → ¬ Blocks sp cp μ' s d)
    (h₄ : ∀ s, Blocks sp cp μ' s c → ∀ t ∈ roster μ'.assign c, (cp c).lt (some t) (some s)) :
    ∃ μ'' : Assignment S C q,
      ((∀ s, ¬ (sp s).lt none (μ''.assign s)) ∧
        ∀ s d, μ''.assign s = some d → ¬ (cp d).lt none (some s)) ∧
      (∀ s, ¬ Blocks sp cp μ'' s c) ∧
      (∀ s d, Blocks sp cp μ'' s d → (roster μ''.assign d).card < q d ∧
        ∀ y ∈ roster μ''.assign d, (cp d).lt (some y) (some s)) ∧
      (∀ s ∈ roster μ''.assign c, s ∉ roster μ'.assign c →
        (roster μ'.assign c).card < q c ∧ Blocks sp cp μ' s c) := by
  classical
  set W := univ.filter fun s => (sp s).lt (some c) (μ'.assign s) with hW
  set k := q c - (roster μ'.assign c).card with hk
  set N := responsiveChoice (cp c) k W with hN
  have hNmem : ∀ s ∈ N, (sp s).lt (some c) (μ'.assign s) ∧ (cp c).lt (some s) none := by
    intro s hs
    obtain ⟨hsW, hacc, -⟩ := (mem_responsiveChoice _ _ _ _).1 hs
    exact ⟨(mem_filter.1 hsW).2, hacc⟩
  have hNc : ∀ s ∈ N, μ'.assign s ≠ some c := fun s hs h => by
    have := (hNmem s hs).1
    rw [h] at this
    exact (sp s).irrefl _ this
  set a : S → Option C := fun s => if s ∈ N then some c else μ'.assign s with ha
  have hrosc : ∀ x, x ∈ roster a c ↔ x ∈ N ∨ x ∈ roster μ'.assign c := by
    intro x
    rw [mem_roster, mem_roster, ha]
    dsimp only
    split_ifs with hx
    · exact ⟨fun _ => Or.inl hx, fun _ => rfl⟩
    · exact ⟨Or.inr, fun h => h.resolve_left hx⟩
  have hrosd : ∀ d, d ≠ c → ∀ x, x ∈ roster a d ↔ x ∉ N ∧ x ∈ roster μ'.assign d := by
    intro d hd x
    rw [mem_roster, mem_roster, ha]
    dsimp only
    split_ifs with hx
    · exact ⟨fun h => absurd (Option.some.inj h) (Ne.symm hd), fun h => absurd hx h.1⟩
    · exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
  have hcardN : N.card ≤ k := by
    rw [hN, card_responsiveChoice]
    exact min_le_left _ _
  have hcap : ∀ d, (roster a d).card ≤ q d := by
    intro d
    by_cases hd : d = c
    · rw [hd]
      have : roster a c ⊆ roster μ'.assign c ∪ N := fun x hx => by
        rcases (hrosc x).1 hx with h | h
        · exact mem_union_right _ h
        · exact mem_union_left _ h
      have h₁ := (card_le_card this).trans (card_union_le _ _)
      have h₂ := μ'.capacity c
      omega
    · exact (card_le_card fun x hx => ((hrosd d hd x).1 hx).2).trans (μ'.capacity d)
  let μ'' : Assignment S C q := ⟨a, hcap⟩
  have hroscN : ∀ x ∈ roster μ''.assign c, x ∉ roster μ'.assign c → x ∈ N := fun x hx hx' =>
    ((hrosc x).1 hx).resolve_right hx'
  -- Every student weakly prefers `μ''` to `μ'`, strictly if she moved.
  have hpref' : ∀ x d, (sp x).lt (some d) (μ''.assign x) → (sp x).lt (some d) (μ'.assign x) := by
    intro x d h
    change (sp x).lt (some d) (a x) at h
    rw [ha] at h
    dsimp only at h
    split_ifs at h with hx
    · exact (sp x).trans h (hNmem x hx).1
    · exact h
  have hIR'' : (∀ s, ¬ (sp s).lt none (μ''.assign s)) ∧
      ∀ s d, μ''.assign s = some d → ¬ (cp d).lt none (some s) := by
    refine ⟨fun s hlt => ?_, fun s d h hlt => ?_⟩
    · change (sp s).lt none (a s) at hlt
      rw [ha] at hlt
      dsimp only at hlt
      split_ifs at hlt with hs
      · have h₁ := (hNmem s hs).1
        cases hμ : μ'.assign s with
        | none =>
          rw [hμ] at h₁
          exact (sp s).irrefl _ ((sp s).trans hlt h₁)
        | some e =>
          rw [hμ] at h₁
          have h₂ := lt_none_of_not_lt (show ¬ (sp s).lt none (some e) from hμ ▸ hIR.1 s)
          exact (sp s).irrefl _ ((sp s).trans hlt ((sp s).trans h₁ h₂))
      · exact hIR.1 s hlt
    · change a s = some d at h
      rw [ha] at h
      dsimp only at h
      split_ifs at h with hs
      · cases Option.some.inj h
        exact (cp c).irrefl _ ((cp c).trans hlt (hNmem s hs).2)
      · exact hIR.2 s d h hlt
  -- `c` is in no blocking pair.
  have hP2 : ∀ s, ¬ Blocks sp cp μ'' s c := by
    intro s hb
    rw [blocks_iff_roster] at hb
    obtain ⟨hpref, hcol⟩ := hb
    have hsN : s ∉ N := fun h => by
      change (sp s).lt (some c) (a s) at hpref
      rw [ha] at hpref
      dsimp only at hpref
      rw [ite_eq_left h] at hpref
      exact (sp s).irrefl _ hpref
    have hpref₀ : (sp s).lt (some c) (μ'.assign s) := hpref' s c hpref
    have hsacc : (cp c).lt (some s) none := by
      rcases hcol with ⟨-, h⟩ | ⟨t, ht, hst⟩
      · exact h
      · exact (cp c).trans hst (lt_none_of_not_lt (hIR''.2 t c (mem_roster.1 ht)))
    obtain ⟨hNk, hNbetter⟩ := responsiveChoice_full
      (mem_filter.2 ⟨mem_univ s, hpref₀⟩) hsacc hsN
    rcases hcol with ⟨hlt, -⟩ | ⟨t, ht, hst⟩
    · -- `c` is full in `μ''`.
      have hdisj : Disjoint (roster μ'.assign c) N := disjoint_left.2 fun x hx hxN =>
        hNc x hxN (mem_roster.1 hx)
      have hsub : roster μ'.assign c ∪ N ⊆ roster μ''.assign c := fun x hx => by
        rcases mem_union.1 hx with h | h
        · exact (hrosc x).2 (Or.inr h)
        · exact (hrosc x).2 (Or.inl h)
      have h₁ := card_le_card hsub
      rw [card_union_of_disjoint hdisj, hNk] at h₁
      have h₂ := μ'.capacity c
      omega
    · rcases (hrosc t).1 ht with htN | htμ
      · exact (cp c).irrefl _ ((cp c).trans hst (hNbetter t htN))
      · have hb' : Blocks sp cp μ' s c := ⟨hpref₀, Or.inr ⟨t, mem_roster.1 htμ, hst⟩⟩
        exact (cp c).irrefl _ ((cp c).trans hst (h₄ s hb' t htμ))
  refine ⟨μ'', hIR'', hP2, fun s d hb => ?_, fun s hs hs' => ?_⟩
  · -- Every blocking pair involves a college with a vacant seat.
    have hdc : d ≠ c := fun h => hP2 s (h ▸ hb)
    rw [blocks_iff_roster] at hb
    obtain ⟨hpref, hcol⟩ := hb
    have hpref₀ := hpref' s d hpref
    have hsacc : (cp d).lt (some s) none := by
      rcases hcol with ⟨-, h⟩ | ⟨t, ht, hst⟩
      · exact h
      · exact (cp d).trans hst (lt_none_of_not_lt (hIR''.2 t d (mem_roster.1 ht)))
    have hnb := h₂ s d hdc
    rw [blocks_iff_roster] at hnb
    have hsR : s ∉ roster μ'.assign d := fun h => by
      rw [mem_roster.1 h] at hpref₀
      exact (sp s).irrefl _ hpref₀
    have hbetter : ∀ y ∈ roster μ'.assign d, (cp d).lt (some y) (some s) := fun y hy =>
      ((cp d).total fun e => hsR (by rw [← Option.some.inj e]; exact hy)).resolve_right
        fun k => hnb ⟨hpref₀, Or.inr ⟨y, hy, k⟩⟩
    have hbetter'' : ∀ y ∈ roster μ''.assign d, (cp d).lt (some y) (some s) := fun y hy =>
      hbetter y ((hrosd d hdc y).1 hy).2
    refine ⟨?_, hbetter''⟩
    rcases hcol with ⟨h, -⟩ | ⟨t, ht, hst⟩
    · exact h
    · exact absurd ((cp d).trans hst (hbetter'' t ht)) ((cp d).irrefl _)
  · -- A student new at `c` blocked `μ'` with `c`, which had a vacant seat.
    have hsN := hroscN s hs hs'
    have hk : 0 < k := lt_of_lt_of_le (card_pos.2 ⟨s, hsN⟩) hcardN
    have hvac : (roster μ'.assign c).card < q c := by omega
    exact ⟨hvac, (hNmem s hsN).1, Or.inl ⟨hvac, (hNmem s hsN).2⟩⟩

open scoped Classical in
-- The number of options a student ranks below `o`.
private noncomputable def rankScore [Fintype C] (p : StrictTotalOrder (Option C)) (o : Option C) :
    ℕ :=
  (univ.filter fun o' => p.lt o o').card

open scoped Classical in
omit [Fintype S] in
-- A better option has more options below it.
private theorem rankScore_lt [Fintype C] {p : StrictTotalOrder (Option C)} {o o' : Option C}
    (h : p.lt o o') :
    rankScore p o' < rankScore p o := by
  unfold rankScore
  refine card_lt_card ⟨fun x hx => mem_filter.2 ⟨mem_univ _, p.trans h (mem_filter.1 hx).2⟩,
    fun hsub => ?_⟩
  have := (mem_filter.1 (hsub (mem_filter.2 ⟨mem_univ o', h⟩))).2
  exact p.irrefl _ this

-- The sum over the students of the number of options each ranks below her college.
private noncomputable def satisfaction [Fintype C] (sp : MPrefsSingle S C) (ν : Assignment S C q) :
    ℕ :=
  ∑ x, rankScore (sp x) (ν.assign x)

open scoped Classical in
private theorem satisfaction_le [Fintype C] (ν : Assignment S C q) :
    satisfaction sp ν ≤ Fintype.card S * Fintype.card (Option C) := by
  unfold satisfaction rankScore
  calc ∑ x, (univ.filter fun o' => (sp x).lt (ν.assign x) o').card
      ≤ ∑ _x : S, Fintype.card (Option C) := sum_le_sum fun x _ => card_le_univ _
    _ = Fintype.card S * Fintype.card (Option C) := by rw [sum_const, card_univ, smul_eq_mul]

-- What filling vacant seats keeps true, from a matching `ν₀` in which `c` is in no blocking
-- pair: individual rationality, every blocking pair involves a college with a vacant seat, of
-- students it prefers to the blocking student, every student weakly prefers her college to her
-- college in `ν₀`, and `c`'s students in `ν₀` dominate its students.
private structure VacancyInv (sp : MPrefsSingle S C) (cp : WPrefsSingle S C) (c : C)
    (ν₀ ν : Assignment S C q) : Prop where
  rational_s : ∀ s, ¬ (sp s).lt none (ν.assign s)
  rational_c : ∀ s d, ν.assign s = some d → ¬ (cp d).lt none (some s)
  blocks : ∀ s d, Blocks sp cp ν s d → (roster ν.assign d).card < q d ∧
    ∀ y ∈ roster ν.assign d, (cp d).lt (some y) (some s)
  improve : ∀ x, ¬ (sp x).lt (ν₀.assign x) (ν.assign x)
  dominates : Dominates (cp c) (q c) (roster ν₀.assign c) (roster ν.assign c)

-- While some college with a vacant seat is in a blocking pair, it admits its best blocking
-- student; this keeps the invariant and makes a student better off.
private theorem exists_vacancy_step [Fintype C] {ν₀ ν : Assignment S C q}
    (hc₀ : ∀ s, ¬ Blocks sp cp ν₀ s c) (hI : VacancyInv sp cp c ν₀ ν) {s₀ : S} {d : C}
    (hb₀ : Blocks sp cp ν s₀ d) :
    ∃ ν' : Assignment S C q, VacancyInv sp cp c ν₀ ν' ∧
      satisfaction sp ν < satisfaction sp ν' := by
  classical
  obtain ⟨x, hxT, hxbest⟩ :=
    exists_extreme_of_trans_of_total (fun a b => (cp d).lt (some a) (some b))
    (fun h k => (cp d).trans h k) (fun hne => (cp d).total fun e => hne (Option.some.inj e))
    (univ.filter fun y => Blocks sp cp ν y d) ⟨s₀, mem_filter.2 ⟨mem_univ _, hb₀⟩⟩
  have hxb : Blocks sp cp ν x d := (mem_filter.1 hxT).2
  obtain ⟨hvac, hworse⟩ := hI.blocks x d hxb
  have hxpref : (sp x).lt (some d) (ν.assign x) := hxb.1
  have hacc_of : ∀ {y e} {r : Finset S}, (∀ t ∈ r, (cp e).lt (some t) none) →
      ((r.card < q e ∧ (cp e).lt (some y) none) ∨ ∃ t ∈ r, (cp e).lt (some y) (some t)) →
      (cp e).lt (some y) none := fun hr h => by
    rcases h with ⟨-, h⟩ | ⟨t, ht, hyt⟩
    · exact h
    · exact (cp _).trans hyt (hr t ht)
  have hRacc : ∀ e, ∀ t ∈ roster ν.assign e, (cp e).lt (some t) none := fun e t ht =>
    lt_none_of_not_lt (hI.rational_c t e (mem_roster.1 ht))
  have hxb' := hxb
  rw [blocks_iff_roster] at hxb'
  have hxacc : (cp d).lt (some x) none := hacc_of (hRacc d) hxb'.2
  have hxR : x ∉ roster ν.assign d := fun h => by
    rw [mem_roster.1 h] at hxpref
    exact (sp x).irrefl _ hxpref
  have hros := roster_update_some' ν.assign x d
  have hcap : ∀ e, (roster (Function.update ν.assign x (some d)) e).card ≤ q e := by
    intro e
    rw [hros]
    split_ifs with he
    · rw [he, card_insert_of_notMem hxR]
      exact hvac
    · exact (card_le_card (erase_subset _ _)).trans (ν.capacity e)
  let ν' : Assignment S C q := ⟨Function.update ν.assign x (some d), hcap⟩
  have hν'x : ν'.assign x = some d := Function.update_self _ _ _
  have hν'y : ∀ y, y ≠ x → ν'.assign y = ν.assign y := fun y h => Function.update_of_ne h _ _
  have hros' : ∀ e, roster ν'.assign e =
      if e = d then insert x (roster ν.assign e) else (roster ν.assign e).erase x := hros
  have hdacc : (sp x).lt (some d) none := by
    cases hνx : ν.assign x with
    | none =>
      rw [hνx] at hxpref
      exact hxpref
    | some e =>
      rw [hνx] at hxpref
      exact (sp x).trans hxpref (lt_none_of_not_lt (hνx ▸ hI.rational_s x))
  refine ⟨ν', ⟨fun y => ?_, fun y e h => ?_, fun y e hb => ?_, fun y => ?_, ?_⟩, ?_⟩
  · by_cases hyx : y = x
    · rw [hyx, hν'x]
      exact fun h => (sp x).irrefl _ ((sp x).trans h hdacc)
    · rw [hν'y y hyx]
      exact hI.rational_s y
  · by_cases hyx : y = x
    · rw [hyx, hν'x] at h
      cases Option.some.inj h
      rw [hyx]
      exact fun h => (cp d).irrefl _ ((cp d).trans h hxacc)
    · rw [hν'y y hyx] at h
      exact hI.rational_c y e h
  · -- The blocking pairs of `ν'`.
    have hb' := hb
    rw [blocks_iff_roster] at hb'
    obtain ⟨hpref, hcol⟩ := hb'
    suffices hall : ∀ z ∈ roster ν'.assign e, (cp e).lt (some z) (some y) by
      refine ⟨?_, hall⟩
      rcases hcol with ⟨h, -⟩ | ⟨t, ht, hyt⟩
      · exact h
      · exact absurd ((cp e).trans hyt (hall t ht)) ((cp e).irrefl _)
    have hRacc' : ∀ t ∈ roster ν'.assign e, (cp e).lt (some t) none := fun t ht =>
      lt_none_of_not_lt (by
        intro hlt
        by_cases htx : t = x
        · rw [htx] at ht
          rw [mem_roster, hν'x] at ht
          cases Option.some.inj ht
          exact (cp d).irrefl _ ((cp d).trans hlt (htx ▸ hxacc))
        · rw [mem_roster, hν'y t htx] at ht
          exact hI.rational_c t e ht hlt)
    have hyacc : (cp e).lt (some y) none := hacc_of hRacc' hcol
    by_cases hed : e = d
    · rw [hed] at hpref hyacc ⊢
      have hyx : y ≠ x := fun h => by
        rw [h, hν'x] at hpref
        exact (sp x).irrefl _ hpref
      rw [hν'y y hyx] at hpref
      have hby : Blocks sp cp ν y d := ⟨hpref, Or.inl ⟨hvac, hyacc⟩⟩
      have hxy := hxbest y (mem_filter.2 ⟨mem_univ _, hby⟩) hyx
      have hold := (hI.blocks y d hby).2
      intro z hz
      rw [hros', ite_eq_left rfl] at hz
      rcases mem_insert.1 hz with rfl | hz
      · exact hxy
      · exact hold z hz
    · rw [hros', ite_eq_right hed]
      by_cases hyx : y = x
      · rw [hyx, hν'x] at hpref
        rw [hyx] at hyacc ⊢
        have hpref₀ : (sp x).lt (some e) (ν.assign x) := (sp x).trans hpref hxpref
        have hxe : x ∉ roster ν.assign e := fun h => by
          rw [mem_roster.1 h] at hpref₀
          exact (sp x).irrefl _ hpref₀
        rw [erase_eq_of_notMem hxe]
        have hcol' : ((roster ν.assign e).card < q e ∧ (cp e).lt (some x) none) ∨
            ∃ t ∈ roster ν.assign e, (cp e).lt (some x) (some t) := by
          rw [hros', ite_eq_right hed, erase_eq_of_notMem hxe] at hcol
          rw [hyx] at hcol
          exact hcol
        exact (hI.blocks x e ((blocks_iff_roster).2 ⟨hpref₀, hcol'⟩)).2
      · rw [hν'y y hyx] at hpref
        have hyR : y ∉ roster ν.assign e := fun h => by
          rw [mem_roster.1 h] at hpref
          exact (sp y).irrefl _ hpref
        by_cases hby : Blocks sp cp ν y e
        · exact fun z hz => (hI.blocks y e hby).2 z (mem_of_mem_erase hz)
        · rw [blocks_iff_roster] at hby
          intro z hz
          have hz' := mem_of_mem_erase hz
          have hzy : z ≠ y := fun h => hyR (h ▸ hz')
          exact ((cp e).total fun h => hzy (Option.some.inj h)).resolve_right
            fun k => hby ⟨hpref, Or.inr ⟨z, hz', k⟩⟩
  · by_cases hyx : y = x
    · rw [hyx, hν'x]
      intro h
      exact hI.improve x ((sp x).trans h hxpref)
    · rw [hν'y y hyx]
      exact hI.improve y
  · -- `c`'s students in `ν₀` still dominate its students.
    intro z hz hz₀
    by_cases hzν : z ∈ roster ν.assign c
    · exact hI.dominates z hzν hz₀
    · have hzx : z = x ∧ d = c := by
        rw [hros'] at hz
        split_ifs at hz with hcd
        · rcases mem_insert.1 hz with h | h
          · exact ⟨h, hcd.symm⟩
          · exact absurd h hzν
        · exact absurd (mem_of_mem_erase hz) hzν
      obtain ⟨rfl, rfl⟩ := hzx
      have hpref₀ : (sp z).lt (some d) (ν₀.assign z) := by
        by_cases he : ν₀.assign z = ν.assign z
        · rw [he]
          exact hxpref
        · rcases (sp z).total (Ne.symm he) with h | h
          · exact (sp z).trans hxpref h
          · exact absurd h (hI.improve z)
      have hnb := hc₀ z
      rw [blocks_iff_roster] at hnb
      refine ⟨le_antisymm (ν₀.capacity d) (not_lt.1 fun h => hnb ⟨hpref₀, Or.inl ⟨h, hxacc⟩⟩),
        fun w hw => ?_⟩
      have hwz : w ≠ z := fun h => hz₀ (h ▸ hw)
      exact ((cp d).total fun h => hwz (Option.some.inj h)).resolve_right
        fun k => hnb ⟨hpref₀, Or.inr ⟨w, hw, k⟩⟩
  · -- Student `x` is better off and the others are not affected.
    unfold satisfaction
    refine sum_lt_sum (fun y _ => ?_) ⟨x, mem_univ x, ?_⟩
    · by_cases hyx : y = x
      · rw [hyx, hν'x]
        exact (rankScore_lt hxpref).le
      · rw [hν'y y hyx]
    · rw [hν'x]
      exact rankScore_lt hxpref

-- Filling vacant seats from a matching `ν₀` in which `c` is in no blocking pair and every blocking
-- pair involves a college with a vacant seat ends at a stable matching, in which `c`'s students
-- are dominated by its students in `ν₀`.
private theorem exists_isStable_of_vacancy [Finite C] (ν₀ : Assignment S C q)
    (hIR₀ : (∀ s, ¬ (sp s).lt none (ν₀.assign s)) ∧
      ∀ s d, ν₀.assign s = some d → ¬ (cp d).lt none (some s))
    (hB₀ : ∀ s d, Blocks sp cp ν₀ s d → (roster ν₀.assign d).card < q d ∧
      ∀ y ∈ roster ν₀.assign d, (cp d).lt (some y) (some s))
    (hc₀ : ∀ s, ¬ Blocks sp cp ν₀ s c) :
    ∃ ν : Assignment S C q, IsStable sp cp ν ∧
      Dominates (cp c) (q c) (roster ν₀.assign c) (roster ν.assign c) := by
  have := Fintype.ofFinite C
  have key : ∀ n, ∀ ν : Assignment S C q,
      Fintype.card S * Fintype.card (Option C) - satisfaction sp ν = n →
      VacancyInv sp cp c ν₀ ν → ∃ ν : Assignment S C q, IsStable sp cp ν ∧
        Dominates (cp c) (q c) (roster ν₀.assign c) (roster ν.assign c) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro ν hn hI
      by_cases hb : ∃ s d, Blocks sp cp ν s d
      · obtain ⟨s, d, hsd⟩ := hb
        obtain ⟨ν', hI', hlt⟩ := exists_vacancy_step hc₀ hI hsd
        have hle := satisfaction_le (sp := sp) ν'
        exact ih _ (by omega) ν' rfl hI'
      · push Not at hb
        exact ⟨ν, ⟨hI.rational_s, hI.rational_c, hb⟩, hI.dominates⟩
  exact key _ ν₀ rfl ⟨hIR₀.1, hIR₀.2, hB₀, fun x => (sp x).irrefl _,
    fun x _ hx => absurd ‹x ∈ roster ν₀.assign c› hx⟩

end Completion

/-! ### The lemma -/

open scoped Classical in
/-- **Colleges whose rejection chains never return cannot gain by dropping.** In a
college-admissions market with responsive preferences and true lists and quotas `(P, q)`, let `μ`
be the outcome of the student-optimal stable mechanism `φ` and `c` a college. If the
rejection-chains algorithm does not return to `c` for any nonempty input `B¹_c ⊆ μ(c)`, then no
dropping strategy `(P'_c, q_c)` of `c` is profitable: `c` weakly prefers `μ(c)` to
`φ((P'_c, P_{-c}), q)(c)`. Moreover, if `B¹_c = {s ∈ μ(c) : ∅ P'_c s}` is nonempty, the matching
`μ'` at the end of the algorithm with input `B¹_c` has these properties under `(P'_c, P_{-c}, q)`:
1. it is individually rational;
2. no college other than `c` is part of a blocking pair;
3. if `(s, c)` blocks `μ'`, then `c` prefers every student of `μ(c)` to `s`;
4. if `(s, c)` blocks `μ'` and `μ'(c)` is nonempty, then `c` ranks every student of `μ'(c)` above
   `s` under `P'_c`.

Source: F. Kojima and P. A. Pathak, "Incentives and stability in large two-sided matching
markets", American Economic Review 99(3) (2009), 608–627 (read in the published article posted by
MIT Economics, and its online appendix on the American Economic Association site), Appendix
B.1.2, Lemma 2 and Lemma 3 (rejection chains) with their proofs; the proof's comparisons, which
the source makes under `P'_c` and carries to `P_c` by the dropping property, are made here by
domination (every student of one set outside the other is ranked below every student of the
other, which is full), derived here. -/
theorem not_lt_of_rejectionChains_returned_eq_false [Fintype S] [DecidableEq S] [Fintype C]
    [DecidableEq C] (M : ResponsiveMarket S C) (c : C)
    (hnr : ∀ B ⊆ roster (studentOptimalMechanism M.quota M.studentPrefs M.collegePrefs).assign c,
      B.Nonempty → (rejectionChains M.quota M.studentPrefs M.collegePrefs c B).returned = false)
    (P : StrictTotalOrder (Option S)) (hP : M.IsDroppingStrategy c P) :
    let μ := studentOptimalMechanism M.quota M.studentPrefs M.collegePrefs
    let cp' := Function.update M.collegePrefs c P
    let B := (roster μ.assign c).filter fun s => P.lt none (some s)
    let μ' := rcMatching M.quota M.studentPrefs M.collegePrefs c B
    ¬ (M.setPrefs c).lt (roster (studentOptimalMechanism M.quota M.studentPrefs cp').assign c)
      (roster μ.assign c) ∧
    (B.Nonempty →
      ((∀ s, ¬ (M.studentPrefs s).lt none (μ'.assign s)) ∧
        ∀ s d, μ'.assign s = some d → ¬ (cp' d).lt none (some s)) ∧
      (∀ s d, d ≠ c → ¬ Blocks M.studentPrefs cp' μ' s d) ∧
      (∀ s, Blocks M.studentPrefs cp' μ' s c →
        ∀ t ∈ roster μ.assign c, (M.collegePrefs c).lt (some t) (some s)) ∧
      (∀ s, Blocks M.studentPrefs cp' μ' s c → (roster μ'.assign c).Nonempty →
        ∀ t ∈ roster μ'.assign c, P.lt (some t) (some s))) := by
  intro μ cp' B μ'
  obtain ⟨hP₁, hP₂⟩ := hP
  have hr : (rejectionChains M.quota M.studentPrefs M.collegePrefs c
      (droppedStudents M.quota M.studentPrefs M.collegePrefs c P)).returned = false := by
    by_cases hne : (droppedStudents M.quota M.studentPrefs M.collegePrefs c P).Nonempty
    · exact hnr _ (filter_subset _ _) hne
    · rw [not_nonempty_iff_eq_empty.1 hne]
      exact rejectionChains_empty
  have i₁ := rc_isRational (q := M.quota) (sp := M.studentPrefs) (cp := M.collegePrefs) (c := c)
    (P := P)
  have i₂ : ∀ s d, d ≠ c → ¬ Blocks M.studentPrefs cp' μ' s d := fun s d hd =>
    rc_not_blocks_of_ne hr hd
  have i₃ : ∀ s, Blocks M.studentPrefs cp' μ' s c →
      (roster μ.assign c).card = M.quota c ∧
        ∀ t ∈ roster μ.assign c, (M.collegePrefs c).lt (some t) (some s) := fun s hb =>
    rc_lt_of_blocks hP₁ hr hb
  have i₄ : ∀ s, Blocks M.studentPrefs cp' μ' s c →
      ∀ t ∈ roster μ'.assign c, P.lt (some t) (some s) := fun s hb =>
    rc_lt_of_blocks' hP₁ hP₂ hr hb
  refine ⟨?_, fun _ => ⟨i₁, i₂, fun s hb => (i₃ s hb).2, fun s hb _ => i₄ s hb⟩⟩
  -- `c` admits its best students among those who prefer it, giving `μ₂`.
  obtain ⟨μ₂, hIR₂, hc₂, hB₂, hnew⟩ := exists_admit (cp := cp') (c := c) μ' i₁ i₂
    (fun s hb t ht => by
      change (Function.update M.collegePrefs c P c).lt (some t) (some s)
      rw [Function.update_self]
      exact i₄ s hb t ht)
  -- Filling vacant seats gives a stable matching `μ₃`.
  obtain ⟨μ₃, hst₃, hdom₃₂⟩ := exists_isStable_of_vacancy μ₂ hIR₂ hB₂ hc₂
  set φ' := studentOptimalMechanism M.quota M.studentPrefs cp'
  -- Colleges are worst off at the student-optimal stable matching.
  have hdomφ : Dominates (cp' c) (M.quota c) (roster μ₃.assign c) (roster φ'.assign c) :=
    fun x hx hxν => card_roster_eq_and_lt_of_studentOptimal isStable_studentOptimalMechanism
      (fun v hv s => studentOptimalMechanism_optimal hv s) hst₃ hx hxν
  have hdom₁ := hdom₃₂.trans hdomφ (μ₂.capacity c)
  have hcp' : cp' c = P := Function.update_self _ _ _
  -- On the students acceptable under the dropping strategy, its order is the true list's.
  have hdom₂ : Dominates (M.collegePrefs c) (M.quota c) (roster μ₂.assign c)
      (roster φ'.assign c) := fun x hx hxν => by
    obtain ⟨hk, hlt⟩ := hdom₁ x hx hxν
    refine ⟨hk, fun y hy => ?_⟩
    have hxacc : P.lt (some x) none := lt_none_of_not_lt
      (hcp' ▸ isStable_studentOptimalMechanism.2.1 x c (mem_roster.1 hx))
    have hyacc : P.lt (some y) none := lt_none_of_not_lt (hcp' ▸ hIR₂.2 y c (mem_roster.1 hy))
    exact (hP₂ y x hyacc hxacc).1 (hcp' ▸ hlt y hy)
  -- `μ(c)` dominates `μ₂(c)`, by Lemma 2 (3).
  have hdom₃ : Dominates (M.collegePrefs c) (M.quota c) (roster μ.assign c)
      (roster μ₂.assign c) := fun x hx hxμ => by
    have hxμ' : x ∉ roster μ'.assign c := fun h => hxμ (rc_mem_roster_c.1 h).1
    exact i₃ x (hnew x hx hxμ').2
  have hdom := hdom₃.trans hdom₂ (μ.capacity c)
  intro hlt
  have hacc : ∀ b ∈ roster μ.assign c, (M.collegePrefs c).lt (some b) none := fun b hb =>
    lt_none_of_not_lt (isStable_studentOptimalMechanism.2.1 b c (mem_roster.1 hb))
  have hAB : (roster φ'.assign c).card ≤ (roster μ.assign c).card := by
    by_cases hsub : roster φ'.assign c ⊆ roster μ.assign c
    · exact card_le_card hsub
    · obtain ⟨x, hx, hxμ⟩ := not_subset.1 hsub
      rw [(hdom x hx hxμ).1]
      exact φ'.capacity c
  rcases M.eq_or_lt_of_forall_lt c (μ.capacity c) hAB hacc
      (fun a ha haμ b hb _ => (hdom a ha haμ).2 b hb) with h | h
  · rw [h] at hlt
    exact (M.setPrefs c).irrefl _ hlt
  · exact (M.setPrefs c).irrefl _ ((M.setPrefs c).trans hlt h)

end MathlibExt.GameTheory.Matching.CollegeAdmissions
