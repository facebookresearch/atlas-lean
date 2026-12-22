/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Capacity bounds and nonpreemptive timetables -/

@[expose] public section

namespace PackingJobs

/-- **Left-justify jobs on their assigned processors.**
Input records consist of a processor and a duration in natural time units. A load vector
gives the next available time for each processor. Emit the start time of each job, update
only its processor and continue in input order. Zero-duration jobs are permitted.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.4, Bin packing, p. 234,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source identifies
the packing and scheduling interpretations; this scan is local. -/
def timetable {P : Type*} [DecidableEq P] (free : P → Nat) : List (P × Nat) → List Nat
  | [] => []
  | (p,t) :: xs => free p :: timetable (Function.update free p (free p+t)) xs

/-- **A valid timed list may insert idle time but cannot preempt or overlap jobs.**
The start of each listed job must be at or after its processor's available time. Its finish
must not exceed the common deadline. The start list must contain precisely one entry per
job. Jobs on different processors may run simultaneously.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.4, Bin packing, p. 234,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The timed-list
semantics with explicit idle time is specified here. -/
def feasible {P : Type*} [DecidableEq P] (D : Nat) (free : P → Nat) :
    List (P × Nat) → List Nat → Prop
  | [], [] => True
  | (p,t) :: xs, s :: ss => free p ≤ s ∧ s+t ≤ D ∧
      feasible D (Function.update free p (s+t)) xs ss
  | _, _ => False

/-- **Amount packed into each processor's bin.**
Sum the durations of the input records selecting the specified processor, counting every
occurrence even for repeated job lengths. Unused processors have load zero.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.4, Bin packing, p. 234,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is the capacity
used in the source's bin interpretation. -/
def load {P : Type*} [DecidableEq P] (p : P) : List (P × Nat) → Nat
  | [] => 0
  | (q,t) :: xs => (if q = p then t else 0) + load p xs

private theorem left_ok {P : Type*} [DecidableEq P] (D : Nat) (xs : List (P × Nat))
    (f : P → Nat) (cap : ∀ p, f p + load p xs ≤ D) : feasible D f xs (timetable f xs) := by
  induction xs generalizing f with
  | nil => trivial
  | cons h xs ih =>
    obtain ⟨q,t⟩ := h
    refine ⟨le_rfl,?_,ih _ ?_⟩
    · have := cap q; simp [load] at this; omega
    · intro p; have h := cap p; by_cases e : q=p
      · subst p; simpa [load,Nat.add_assoc] using h
      · simpa [load,e,Function.update_of_ne (Ne.symm e)] using h

private theorem capacity {P : Type*} [DecidableEq P] (D : Nat) (xs : List (P × Nat))
    (ss : List Nat) (f : P → Nat) (init : ∀ p, f p ≤ D) (h : feasible D f xs ss) :
    ∀ p, f p + load p xs ≤ D := by
  induction xs generalizing ss f with
  | nil => simpa [load] using init
  | cons h₀ xs ih =>
    obtain ⟨q,t⟩ := h₀; cases ss with
    | nil => contradiction
    | cons s ss =>
      obtain ⟨start,bound,rest⟩ := h
      have hi : ∀ p, Function.update f q (s+t) p ≤ D := by
        intro p; by_cases e : p=q
        · subst p; simpa using bound
        · simpa [Function.update_of_ne e] using init p
      intro p; have hl := ih ss _ hi rest p
      by_cases e : q=p
      · subst p; simp [load] at hl ⊢; omega
      · simpa [load,e,Function.update_of_ne (Ne.symm e)] using hl

/-- **Packing capacity is equivalent to a timed schedule and the scan finds one.**
For a list of processor assignments and natural durations, start all processors at zero.
The bin loads do not exceed the deadline exactly when a legal start-time list exists. The
left-justified times already witness this condition, so no idle-time search is needed.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.4, Bin packing, p. 234,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The equivalence is
proved here for the explicit nonpreemptive timetable model. -/
theorem packing_iff {P : Type*} [DecidableEq P] (D : Nat) (xs : List (P × Nat)) :
    ((∀ p, load p xs ≤ D) ↔ ∃ ss, feasible D (fun _ => 0) xs ss) ∧
    ((∀ p, load p xs ≤ D) ↔ feasible D (fun _ => 0) xs (timetable (fun _ => 0) xs)) := by
  have make (h : ∀ p, load p xs ≤ D) := left_ok D xs (fun _ => 0) (by simpa using h)
  have get (ss : List Nat) (h : feasible D (fun _ => 0) xs ss) : ∀ p, load p xs ≤ D := by
    simpa using capacity D xs ss (fun _ => 0) (fun _ => Nat.zero_le _) h
  exact ⟨⟨fun h => ⟨_,make h⟩,fun ⟨ss,h⟩ => get ss h⟩,⟨make,get _⟩⟩

end PackingJobs
