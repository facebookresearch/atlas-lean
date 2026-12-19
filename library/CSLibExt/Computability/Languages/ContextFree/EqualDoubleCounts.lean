/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.StringMatching.Basic
public import CSLibExt.Computability.Automata.VisiblyPushdown
import Mathlib.Data.List.Induction

/-!
# Equal counts of adjacent doubles in binary words

We use `false` for zero and `true` for one. Occurrences are counted by starting offset.
-/

@[expose] public section

namespace Cslib.Language

open Cslib.Algorithms.Lean.StringMatching (occurrences MatchAt)
open Cslib.Automata.VisiblyPushdown (equalLetterCounts equalLetterCounts_isContextFree)

/-- **Equal counts of adjacent doubles.** This binary language consists of the words with as
many contiguous occurrences of $00$ as of $11$, counting overlapping occurrences.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 5, Exercise 1(e), p. 19, and Lecture 3, Exercise 3(u), p. 22,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. These questions use the
same binary language, asking respectively for a grammar and a proof of nonregularity. The
starting-offset count allows overlaps. -/
def equalDoubleCounts : Language Bool :=
  {w | (occurrences [false, false] w).length = (occurrences [true, true] w).length}

private abbrev doubles (d : Bool) (w : List Bool) := (occurrences [d, d] w).length

-- Prepending one letter preserves the old offsets, shifted by one, and may add offset zero.
private theorem doubles_cons (d a b : Bool) (w : List Bool) :
    doubles d (a :: b :: w) = doubles d (b :: w) + (if d = a ∧ d = b then 1 else 0) := by
  unfold doubles occurrences
  rw [List.length_cons (a := a), List.range_succ_eq_map, List.filter_cons, List.filter_map]
  have shift (i : ℕ) : MatchAt [d, d] (a :: b :: w) i.succ ↔ MatchAt [d, d] (b :: w) i := by
    simp [MatchAt]
  have start : MatchAt [d, d] (a :: b :: w) 0 ↔ d = a ∧ d = b := by simp [MatchAt]
  simp only [Function.comp_def, decide_eq_true_eq, shift, start]
  split <;> simp [*]

-- With the endpoints stripped, their combined contribution is +1, -1, or zero.
private theorem endpoint_difference (a b : Bool) (u : List Bool) :
    (doubles false (a :: (u ++ [b])) : ℤ) - doubles true (a :: (u ++ [b])) =
      (u.count false : ℤ) - u.count true + (if a = b then (if a then -1 else 1) else 0) := by
  induction u generalizing a with
  | nil => cases a <;> cases b <;> decide
  | cons c u ih =>
    simp only [List.cons_append, doubles_cons, Nat.cast_add]
    specialize ih c
    cases a <;> cases b <;> cases c <;> simp_all <;> omega

private theorem mem_balanced (d : Bool) (w : List Bool) :
    w ∈ equalLetterCounts ↔ w.count d = w.count (!d) := by
  change w.count false = w.count true ↔ _
  cases d <;> simp [eq_comm]

-- At the first prefix with a strict surplus of d, its last d follows a balanced prefix.
private theorem split_surplus (d : Bool) (w : List Bool) (h : w.count (!d) < w.count d) :
    ∃ x y, w = x ++ d :: y ∧ x ∈ equalLetterCounts := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton w a ih =>
    by_cases hw : w.count (!d) < w.count d
    · obtain ⟨x, y, rfl, hx⟩ := ih hw
      exact ⟨x, y ++ [a], by simp, hx⟩
    · have ha : a = d := by
        cases d <;> cases a <;> simp_all <;> omega
      subst a
      refine ⟨w, [], rfl, (mem_balanced d w).2 ?_⟩
      cases d <;> simp_all <;> omega

private abbrev oneExtra (d : Bool) : Language Bool :=
  equalLetterCounts * ({[d]} : Language Bool) * equalLetterCounts

private theorem mem_oneExtra (d : Bool) (w : List Bool) :
    w ∈ oneExtra d ↔ w.count d = w.count (!d) + 1 := by
  constructor
  · simp only [oneExtra, Language.mem_mul]
    rintro ⟨_, ⟨x, hx, _, rfl, rfl⟩, y, hy, rfl⟩
    rw [mem_balanced d] at hx hy
    cases d <;> simp_all <;> omega
  · intro h
    obtain ⟨x, y, rfl, hx⟩ := split_surplus d w (by omega)
    refine ⟨x ++ [d], ⟨x, hx, [d], rfl, rfl⟩, y, (mem_balanced d y).2 ?_, by simp⟩
    rw [mem_balanced d] at hx
    cases d <;> simp_all <;> omega

private def middle (a b : Bool) : Language Bool :=
  if a = b then oneExtra (!a) else equalLetterCounts

private theorem mem_endpoints (a b : Bool) (u : List Bool) :
    a :: (u ++ [b]) ∈ equalDoubleCounts ↔ u ∈ middle a b := by
  change doubles false _ = doubles true _ ↔ _
  have h := endpoint_difference a b u
  cases a <;> cases b <;> simp [middle, mem_oneExtra, mem_balanced false] at * <;> omega

private abbrev framed (a b : Bool) : Language Bool :=
  ({[a]} : Language Bool) * middle a b * {[b]}

private theorem mem_framed (a b : Bool) (w : List Bool) :
    w ∈ framed a b ↔ ∃ u ∈ middle a b, w = a :: (u ++ [b]) := by
  constructor
  · rintro ⟨_, ⟨_, rfl, u, hu, rfl⟩, _, rfl, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨a :: u, ⟨[a], rfl, u, hu, rfl⟩, [b], rfl, rfl⟩

private abbrev shortWords : Language Bool := {w | w.length ≤ 1}

private theorem decomposition : equalDoubleCounts = shortWords +
    ((framed false false + framed false true) + (framed true false + framed true true)) := by
  ext w
  suffices h : w ∈ equalDoubleCounts ↔ w ∈ shortWords ∨ ∃ a b, w ∈ framed a b by
    simpa only [Language.mem_add, Bool.exists_bool] using h
  constructor
  · intro hw
    induction w using List.bidirectionalRec with
    | nil => exact Or.inl (Nat.zero_le _)
    | singleton a => exact Or.inl (le_refl 1)
    | cons_append a u b _ =>
      right
      exact ⟨a, b, (mem_framed ..).2 ⟨u, (mem_endpoints ..).1 hw, rfl⟩⟩
  · rintro (hlen | ⟨a, b, h⟩)
    · change w.length ≤ 1 at hlen
      cases w with
      | nil => rfl
      | cons a w =>
        cases w with
        | nil => cases a <;> rfl
        | cons => simp at hlen
    · obtain ⟨u, hu, rfl⟩ := (mem_framed ..).1 h
      exact (mem_endpoints ..).2 hu

/-- **Equal counts of adjacent doubles form a context-free language.** There is a context-free
grammar generating exactly the binary words with equally many overlapping occurrences of $00$
and $11$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 5, Exercise 1(e), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for a
grammar for binary words with equal counts of the two constant doublets. The context-freeness
proof is given here. -/
theorem equalDoubleCounts_isContextFree : equalDoubleCounts.IsContextFree := by
  have letter (a : Bool) : ({[a]} : Language Bool).IsContextFree :=
    IsContextFree.of_finite (Set.finite_singleton _)
  have frame (a b : Bool) : (framed a b).IsContextFree := by
    apply IsContextFree.mul _ (letter b)
    apply IsContextFree.mul (letter a)
    unfold middle
    split
    · exact IsContextFree.mul (IsContextFree.mul equalLetterCounts_isContextFree (letter _))
        equalLetterCounts_isContextFree
    · exact equalLetterCounts_isContextFree
  rw [decomposition]
  apply IsContextFree.add (IsContextFree.of_length_le 1 (fun _ h => h))
  exact IsContextFree.add (IsContextFree.add (frame false false) (frame false true))
    (IsContextFree.add (frame true false) (frame true true))

private theorem mem_blocks (m n : ℕ) :
    List.replicate (m + 1) false ++ List.replicate (n + 1) true ∈ equalDoubleCounts ↔ m = n := by
  rw [List.replicate_succ, List.replicate_succ', List.cons_append, ← List.append_assoc,
    mem_endpoints]
  simp [middle, mem_balanced false, List.count_replicate]

/-- **Equal counts of adjacent doubles do not form a regular language.** No finite automaton
recognizes exactly the binary words with equally many overlapping occurrences of $00$ and $11$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 3, Exercise 3(u), p. 22,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
nonregularity of this binary substring-count language. The proof is given here. -/
theorem equalDoubleCounts_not_isRegular : ¬equalDoubleCounts.IsRegular := by
  rintro ⟨Q, inst, D, hD⟩
  let : Fintype Q := inst
  apply not_injective_infinite_finite (fun n : ℕ => D.eval (List.replicate (n + 1) false))
  intro m n h
  apply (mem_blocks m n).1
  have hn := (mem_blocks n n).2 rfl
  rw [← hD, D.mem_accepts, DFA.eval, D.evalFrom_of_append] at hn ⊢
  exact (congrArg (fun q => D.evalFrom q (List.replicate (n + 1) true) ∈ D.accept) h).mpr hn

end Cslib.Language
