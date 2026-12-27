/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Aho_Corasick/Aho_Corasick.thy` (Archive of Formal Proofs, entry
"Aho-Corasick String Matching", 2026): Copyright (c) the Archive of Formal
Proofs contributors. Licensed under the BSD license in `thys/LICENSE` of the
AFP distribution.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.AhoCorasick

import Mathlib.Data.List.Dedup
import Mathlib.Data.Set.Basic

/-!
# Aho–Corasick: an executable reference scanner

The specification module defines `stateSpec` and `ReportsSpec` and leaves the
scanner open. This module supplies it. The states are the deduplicated
prefixes of the patterns, the canonical state after a word is the longest
state that's a suffix of it, and the failure link of a state is its longest
proper suffix that's still a state. Following failure links until a state can
consume the next symbol gives the recognizable Aho–Corasick transition, and
the main theorems say it agrees with the canonical transition and that the
resulting scan reports exactly `ReportsSpec`.

This is a reference procedure, not the linear-time implementation. Each
canonical transition rescans the finite list of pattern prefixes, and the
failure step recomputes failure links by filtering that list rather than
walking a trie with precomputed goto, failure, and output functions. No cost
bound is claimed; what the module gives a future trie implementation is a
proved executable semantics to refine against.

Empty patterns never appear in the output, matching `ReportsSpec`. The empty
dictionary and the empty text both scan to no reports.

## Main results

* `state_eq_stateSpec`: the executable canonical state is the specified one.
* `state_snoc`: the next state depends only on the current state and the
  next symbol.
* `failureStep_refines`: following failure links computes the canonical
  transition.
* `searchFailure_correct_reportsSpec`: the failure-link scan reports exactly
  `ReportsSpec`, and `search_correct` states the same content for the
  canonical scan as occurrences ending at each position.

## References

* A. V. Aho and M. J. Corasick, *Efficient string matching: an aid to
  bibliographic search*, Comm. ACM 18 (1975), 333–340.
* *Aho-Corasick String Matching*, Archive of Formal Proofs (2026), the
  Isabelle development this module adapts.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.StringMatching.AhoCorasick

universe u


variable {α : Type u} [DecidableEq α]

/-! ## Suffixes, in the form Isabelle's `Sublist` theory provides them -/

omit [DecidableEq α] in
private theorem suffix_eq_drop {s w : List α} (h : s <:+ w) :
    s = w.drop (w.length - s.length) := by
  obtain ⟨t, rfl⟩ := h
  simp

omit [DecidableEq α] in
/-- Isabelle's `suffix_length_suffix`: of two suffixes of a word, the
shorter is a suffix of the longer. Almost every argument in this file goes
through it. -/
private theorem suffix_length_suffix {s t w : List α} (hs : s <:+ w)
    (ht : t <:+ w) (h : s.length ≤ t.length) : s <:+ t := by
  refine ⟨t.take (t.length - s.length), ?_⟩
  rw [suffix_eq_drop hs, suffix_eq_drop ht]
  have h₁ : t.length ≤ w.length := ht.length_le
  have e : (w.drop (w.length - t.length)).drop (t.length - s.length) =
      w.drop (w.length - s.length) := by
    rw [List.drop_drop]
    congr 1
    omega
  have htake := List.take_append_drop (t.length - s.length)
    (w.drop (w.length - t.length))
  rw [e] at htake
  have hs : s.length ≤ w.length := hs.length_le
  simp only [List.length_drop]
  have : w.length - (w.length - t.length) -
      (w.length - (w.length - s.length)) = t.length - s.length := by omega
  rw [this]
  exact htake

omit [DecidableEq α] in
private theorem suffix_antisymm {s t : List α} (h₁ : s <:+ t) (h₂ : t <:+ s) :
    s = t := by
  have hle₁ := h₁.length_le
  have hle₂ := h₂.length_le
  obtain ⟨u, hu⟩ := h₁
  have hu0 : u = [] := by
    apply List.eq_nil_of_length_eq_zero
    have : t.length = u.length + s.length := by rw [← hu]; simp
    omega
  simp only [hu0, List.nil_append] at hu
  exact hu

/-! ## Pattern-prefix states and the canonical state -/

/-- Every prefix of every pattern, with the empty state included. -/
def states (pats : List (List α)) : List (List α) :=
  ([] :: (pats.map List.inits).flatten).dedup

/-- The states are the empty word and the prefixes of the patterns. -/
theorem mem_states {pats : List (List α)} {q : List α} :
    q ∈ states pats ↔ q = [] ∨ ∃ p ∈ pats, q <+: p := by
  simp [states, List.mem_inits]

@[simp] theorem nil_mem_states (pats : List (List α)) :
    [] ∈ states pats := by simp [mem_states]

/-- The longest list in a list of lists, preferring earlier entries on ties. -/
def longestList : List (List α) → List α
  | [] => []
  | x :: xs =>
      let y := longestList xs
      if x.length < y.length then y else x

omit [DecidableEq α] in
private theorem longestList_member : ∀ {xs : List (List α)}, xs ≠ [] →
    longestList xs ∈ xs := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
      intro _
      simp only [longestList]
      by_cases h : xs = []
      · subst h; simp [longestList]
      · split_ifs
        · exact List.mem_cons_of_mem _ (ih h)
        · simp

omit [DecidableEq α] in
private theorem longestList_longest : ∀ {xs : List (List α)} {x : List α},
    x ∈ xs → x.length ≤ (longestList xs).length := by
  intro xs
  induction xs with
  | nil => simp
  | cons y ys ih =>
      intro x hx
      simp only [longestList]
      by_cases h : y.length < (longestList ys).length
      · rw [ite_eq_left h]
        cases hx with
        | head => omega
        | tail _ ht => exact ih ht
      · rw [ite_eq_right h]
        cases hx with
        | head => exact le_rfl
        | tail _ ht =>
            have := ih ht
            omega

/-- The states that are suffixes of a word. -/
def candidates (pats : List (List α)) (w : List α) :
    List (List α) :=
  (states pats).filter fun q => q <:+ w

/-- The canonical state: the longest suffix of the text read so far that's
also a prefix of some pattern. -/
def state (pats : List (List α)) (w : List α) : List α :=
  longestList (candidates pats w)

private theorem candidates_nonempty (pats : List (List α)) (w : List α) :
    candidates pats w ≠ [] := by
  intro h
  have : [] ∈ candidates pats w := by
    simp [candidates]
  rw [h] at this
  cases this

private theorem state_mem_candidates (pats : List (List α)) (w : List α) :
    state pats w ∈ candidates pats w :=
  longestList_member (candidates_nonempty pats w)

/-- The canonical state is a state. -/
theorem state_in_states (pats : List (List α)) (w : List α) :
    state pats w ∈ states pats := by
  have := state_mem_candidates pats w
  exact (List.mem_filter.mp this).1

/-- The canonical state is a suffix of the word read so far. -/
theorem state_suffix (pats : List (List α)) (w : List α) :
    state pats w <:+ w := by
  have := state_mem_candidates pats w
  exact of_decide_eq_true (List.mem_filter.mp this).2

/-- No state that's a suffix of the word is longer than the canonical state. -/
theorem state_longest {pats : List (List α)} {q w : List α}
    (hq : q ∈ states pats) (h : q <:+ w) :
    q.length ≤ (state pats w).length :=
  longestList_longest (List.mem_filter.mpr ⟨hq, by simp [h]⟩)

private theorem pattern_is_state {pats : List (List α)} {p : List α}
    (h : p ∈ pats) : p ∈ states pats := by
  rw [mem_states]
  exact Or.inr ⟨p, h, ⟨[], by simp⟩⟩

private theorem state_snoc_prefix_closed {pats : List (List α)} {r : List α}
    {x : α} (h : r ++ [x] ∈ states pats) : r ∈ states pats := by
  rw [mem_states] at h ⊢
  rcases h with h | ⟨p, hp, hpre⟩
  · simp at h
  · exact Or.inr ⟨p, hp, (List.prefix_append r [x]).trans hpre⟩

/-- A pattern is a suffix of the canonical state exactly when it's a suffix of the word. -/
theorem pattern_suffix_state_iff {pats : List (List α)} {p w : List α}
    (hp : p ∈ pats) : p <:+ state pats w ↔ p <:+ w := by
  constructor
  · intro h
    exact h.trans (state_suffix pats w)
  · intro h
    exact suffix_length_suffix h (state_suffix pats w)
      (state_longest (pattern_is_state hp) h)

@[simp] theorem state_nil (pats : List (List α)) :
    state pats [] = [] := by
  have := state_suffix pats []
  obtain ⟨t, ht⟩ := this
  simp only [List.append_eq_nil_iff] at ht
  exact ht.2

/-! ## The state-only transition

The canonical state is defined from the whole text read so far, which makes
it look like something an automaton couldn't maintain. This section is the
theorem that says otherwise. -/

/-- The canonical transition: extend the current state by one symbol and reduce it to a state. -/
def step (pats : List (List α)) (q : List α) (x : α) : List α :=
  state pats (q ++ [x])

omit [DecidableEq α] in
private theorem suffix_snoc_mono {q w : List α} (h : q <:+ w) (x : α) :
    q ++ [x] <:+ w ++ [x] := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t, by simp [List.append_assoc]⟩

private theorem state_suffix_next_window {pats : List (List α)} {q w r : List α}
    {x : α} (hq : q = state pats w) (hr : r ∈ states pats)
    (h : r <:+ w ++ [x]) : r <:+ q ++ [x] := by
  subst hq
  rcases List.eq_nil_or_concat r with rfl | ⟨r', y, rfl⟩
  · exact List.nil_suffix
  · have hy : y = x := by
      obtain ⟨t, ht⟩ := h
      have := congrArg List.getLast? ht
      simpa using this
    subst hy
    have hr' : r' <:+ w := by
      obtain ⟨t, ht⟩ := h
      refine ⟨t, ?_⟩
      have := congrArg List.dropLast ht
      simpa [List.dropLast_append] using this
    rw [List.concat_eq_append] at hr h ⊢
    have hstate := state_snoc_prefix_closed hr
    have hle := state_longest hstate hr'
    exact suffix_snoc_mono
      (suffix_length_suffix hr' (state_suffix pats w) hle) y

/-- Two canonical states that are suffixes of each other are equal, which
is how both transition theorems finish. -/
private theorem state_eq_of_suffixes {pats : List (List α)}
    {u v : List α}
    (h₁ : state pats u <:+ v) (h₂ : state pats v <:+ u) :
    state pats u = state pats v := by
  apply suffix_antisymm
  · exact suffix_length_suffix h₁ (state_suffix pats v)
      (state_longest (state_in_states pats u) h₁)
  · exact suffix_length_suffix h₂ (state_suffix pats u)
      (state_longest (state_in_states pats v) h₂)

/-- **State-only transition.** The state after one more symbol depends only on the current state a
nd that symbol, not on the whole text. -/
theorem state_snoc (pats : List (List α)) (w : List α) (x : α) :
    state pats (w ++ [x]) = step pats (state pats w) x := by
  unfold step
  apply state_eq_of_suffixes
  · exact state_suffix_next_window rfl (state_in_states pats _)
      (state_suffix pats _)
  · exact (state_suffix pats _).trans
      (suffix_snoc_mono (state_suffix pats w) x)

/-- Folding the canonical transition over a fragment tracks the state of the whole consumed prefix
. -/
theorem state_foldl_from {pats : List (List α)} :
    ∀ {xs w q : List α}, q = state pats w →
      xs.foldl (step pats) q = state pats (w ++ xs) := by
  intro xs
  induction xs with
  | nil => intro w q h; simp [h]
  | cons x xs ih =>
      intro w q h
      subst h
      simp only [List.foldl_cons]
      rw [← state_snoc]
      have := ih (w := w ++ [x]) (q := state pats (w ++ [x])) rfl
      rwa [show w ++ x :: xs = (w ++ [x]) ++ xs by simp [List.append_assoc]]

/-- Folding the canonical transition from the empty state computes the canonical state. -/
theorem state_foldl (pats : List (List α)) (xs : List α) :
    xs.foldl (step pats) [] = state pats xs := by
  have := state_foldl_from (pats := pats) (xs := xs) (w := []) (q := [])
    (by simp)
  simpa using this


/-- The canonical state after a text prefix, as a fold. -/
theorem state_foldl_take (pats : List (List α)) (i : ℕ) (text : List α) :
    (text.take i).foldl (step pats) [] = state pats (text.take i) :=
  state_foldl pats _

/-! ## Failure links

The failure link of a state is its longest proper suffix that's still a
state. Following failure links until a state can consume the next symbol is
the recognizable Aho–Corasick transition, and the main theorem here says it
agrees with the canonical one. -/

/-- The states that are proper suffixes of a state. -/
def properSuffixCandidates (pats : List (List α)) (q : List α) :
    List (List α) :=
  (states pats).filter fun r => r <:+ q ∧ r ≠ q

/-- The failure link of a state: its longest proper suffix that's still a state. -/
def failure (pats : List (List α)) (q : List α) : List α :=
  longestList (properSuffixCandidates pats q)

private theorem properSuffixCandidates_nonempty {pats : List (List α)}
    {q : List α} (h : q ≠ []) :
    properSuffixCandidates pats q ≠ [] := by
  intro hempty
  have : [] ∈ properSuffixCandidates pats q := by
    simp [properSuffixCandidates, h]
  rw [hempty] at this
  cases this

private theorem failure_mem {pats : List (List α)} {q : List α}
    (h : q ≠ []) : failure pats q ∈ properSuffixCandidates pats q :=
  longestList_member (properSuffixCandidates_nonempty h)

/-- The failure link of a nonempty state is a state. -/
theorem failure_in_states {pats : List (List α)} {q : List α} (h : q ≠ []) :
    failure pats q ∈ states pats :=
  (List.mem_filter.mp (failure_mem h)).1

/-- The failure link is a suffix of the state. -/
theorem failure_suffix {pats : List (List α)} {q : List α} (h : q ≠ []) :
    failure pats q <:+ q :=
  (of_decide_eq_true (List.mem_filter.mp (failure_mem h)).2).1

/-- The failure link of a nonempty state isn't the state itself. -/
theorem failure_proper {pats : List (List α)} {q : List α} (h : q ≠ []) :
    failure pats q ≠ q :=
  (of_decide_eq_true (List.mem_filter.mp (failure_mem h)).2).2

/-- Failure links get strictly shorter, which is why following them terminates. -/
theorem length_failure_less {pats : List (List α)} {q : List α}
    (h : q ≠ []) : (failure pats q).length < q.length := by
  obtain ⟨t, ht⟩ := failure_suffix (pats := pats) h
  have hle : (failure pats q).length ≤ q.length := (failure_suffix h).length_le
  by_contra hlt
  push Not at hlt
  have : t = [] := by
    apply List.eq_nil_of_length_eq_zero
    have : q.length = t.length + (failure pats q).length := by
      have := congrArg List.length ht; simpa using this.symm
    omega
  simp only [this, List.nil_append] at ht
  exact failure_proper h ht

/-- No proper suffix state is longer than the failure link. -/
theorem failure_longest {pats : List (List α)} {r q : List α}
    (hr : r ∈ states pats) (h : r <:+ q) (hne : r ≠ q) :
    r.length ≤ (failure pats q).length :=
  longestList_longest (List.mem_filter.mpr ⟨hr, by simp [h, hne]⟩)

private theorem state_self_if_state {pats : List (List α)} {q : List α}
    (h : q ∈ states pats) : state pats q = q := by
  apply suffix_antisymm (state_suffix pats q)
  exact suffix_length_suffix ⟨[], by simp⟩ (state_suffix pats q)
    (state_longest h ⟨[], by simp⟩)

private theorem state_singleton_if_no_state {pats : List (List α)} {x : α}
    (h : [x] ∉ states pats) : state pats [x] = [] := by
  have hle := (state_suffix pats [x]).length_le
  by_contra hne
  have : state pats [x] = [x] := by
    obtain ⟨t, ht⟩ := state_suffix pats [x]
    cases t with
    | nil => simpa using ht
    | cons y t =>
        exfalso
        apply hne
        have hlen : (state pats [x]).length = 0 := by
          have h := congrArg List.length ht
          simp only [List.length_append, List.length_cons, List.length_nil] at h
          omega
        exact List.eq_nil_of_length_eq_zero hlen
  exact h (this ▸ state_in_states pats [x])

private theorem state_suffix_fail_next {pats : List (List α)} {q r : List α}
    {x : α} (hq : q ≠ []) (hnot : q ++ [x] ∉ states pats)
    (hr : r ∈ states pats) (h : r <:+ q ++ [x]) :
    r <:+ failure pats q ++ [x] := by
  rcases List.eq_nil_or_concat r with rfl | ⟨r', y, rfl⟩
  · exact List.nil_suffix
  · have hy : y = x := by
      obtain ⟨t, ht⟩ := h
      have := congrArg List.getLast? ht
      simpa using this
    subst hy
    rw [List.concat_eq_append] at hr h ⊢
    have hr' : r' <:+ q := by
      obtain ⟨t, ht⟩ := h
      refine ⟨t, ?_⟩
      have := congrArg List.dropLast ht
      simpa [List.dropLast_append] using this
    have hstate := state_snoc_prefix_closed hr
    have hproper : r' ≠ q := fun hh => hnot (hh ▸ hr)
    exact suffix_snoc_mono (suffix_length_suffix hr' (failure_suffix hq)
      (failure_longest hstate hr' hproper)) y

private theorem step_fail_eq {pats : List (List α)} {q : List α} {x : α}
    (_hq : q ∈ states pats) (hne : q ≠ [])
    (hnot : q ++ [x] ∉ states pats) :
    step pats (failure pats q) x = step pats q x := by
  unfold step
  apply state_eq_of_suffixes
  · exact (state_suffix pats _).trans
      (suffix_snoc_mono (failure_suffix hne) x)
  · exact state_suffix_fail_next hne hnot (state_in_states pats _)
      (state_suffix pats _)

/-- The recursive failure-link transition. Termination is the failure link
being strictly shorter, which Isabelle supplies as a measure and Lean takes
from `termination_by`. -/
def failureStep (pats : List (List α)) (q : List α) (x : α) : List α :=
  if q ++ [x] ∈ states pats then q ++ [x]
  else if q = [] then []
  else failureStep pats (failure pats q) x
termination_by q.length
decreasing_by
  apply length_failure_less
  assumption

/-- **Failure links compute the canonical transition.** Following failure links until a state can 
consume the symbol gives the canonical next state. -/
theorem failureStep_refines {pats : List (List α)} {q : List α} {x : α}
    (hq : q ∈ states pats) : failureStep pats q x = step pats q x := by
  induction hlen : q.length using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    unfold failureStep
    by_cases hnext : q ++ [x] ∈ states pats
    · rw [ite_eq_left hnext]
      exact (state_self_if_state hnext).symm
    · rw [ite_eq_right hnext]
      by_cases hq0 : q = []
      · subst hq0
        simp [step, state_singleton_if_no_state hnext]
      · rw [ite_eq_right hq0,
          ih _ (by rw [← hlen]; exact length_failure_less hq0) (failure_in_states hq0) rfl]
        exact step_fail_eq hq hq0 hnext

/-- Folding the failure-link transition over a fragment tracks the canonical state. -/
theorem failureState_foldl_from {pats : List (List α)} :
    ∀ {xs w q : List α}, q = state pats w →
      xs.foldl (failureStep pats) q = state pats (w ++ xs) := by
  intro xs
  induction xs with
  | nil => intro w q h; simp [h]
  | cons x xs ih =>
      intro w q h
      subst h
      simp only [List.foldl_cons]
      rw [failureStep_refines (state_in_states pats w), ← state_snoc]
      have := ih (w := w ++ [x]) (q := state pats (w ++ [x])) rfl
      rwa [show w ++ x :: xs = (w ++ [x]) ++ xs by simp [List.append_assoc]]

/-- Folding the failure-link transition from the empty state computes the canonical state. -/
theorem failureState_foldl (pats : List (List α)) (xs : List α) :
    xs.foldl (failureStep pats) [] = state pats xs := by
  have := failureState_foldl_from (pats := pats) (xs := xs) (w := []) (q := [])
    (by simp)
  simpa using this

/-- The canonical state after a text prefix, as a failure-link fold. -/
theorem failureState_foldl_take (pats : List (List α)) (i : ℕ)
    (text : List α) :
    (text.take i).foldl (failureStep pats) [] = state pats (text.take i) :=
  failureState_foldl pats _

/-! ## Search, three ways, and one correctness theorem -/

/-- The nonempty patterns that are suffixes of a state, in dictionary order. -/
def output (pats : List (List α)) (q : List α) : List (List α) :=
  pats.filter fun p => p ≠ [] ∧ p <:+ q

/-- The output at the canonical state is the nonempty patterns ending at the current position. -/
theorem output_state (pats : List (List α)) (w : List α) :
    {p | p ∈ output pats (state pats w)} =
      {p | p ∈ pats ∧ p ≠ [] ∧ p <:+ w} := by
  ext p
  simp only [output, List.mem_filter, Set.mem_ofPred_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, hne, h⟩
    exact ⟨hp, hne, (pattern_suffix_state_iff hp).mp h⟩
  · rintro ⟨hp, hne, h⟩
    exact ⟨hp, hne, (pattern_suffix_state_iff hp).mpr h⟩

/-- Canonical reports for a remaining fragment, given the text already read and its length. -/
def searchFrom (pats : List (List α)) : List α → ℕ → List α →
    List (List α × ℕ)
  | _, _, [] => []
  | w, i, x :: xs =>
      let w' := w ++ [x]
      (output pats (state pats w')).map (fun p => (p, i)) ++
        searchFrom pats w' (i + 1) xs

/-- Reports from the canonical scan, each paired with the zero-based position where it ends. -/
def search (pats : List (List α)) (text : List α) :
    List (List α × ℕ) :=
  searchFrom pats [] 0 text

/-- Reports for a remaining fragment, given only the current state. -/
def searchStatesFrom (pats : List (List α)) : List α → ℕ → List α →
    List (List α × ℕ)
  | _, _, [] => []
  | q, i, x :: xs =>
      let q' := step pats q x
      (output pats q').map (fun p => (p, i)) ++
        searchStatesFrom pats q' (i + 1) xs

/-- Reports from the scan that carries only the current canonical state. -/
def searchStates (pats : List (List α)) (text : List α) :
    List (List α × ℕ) :=
  searchStatesFrom pats [] 0 text

/-- Reports for a remaining fragment, given the state and following failure links. -/
def searchFailureFrom (pats : List (List α)) : List α → ℕ → List α →
    List (List α × ℕ)
  | _, _, [] => []
  | q, i, x :: xs =>
      let q' := failureStep pats q x
      (output pats q').map (fun p => (p, i)) ++
        searchFailureFrom pats q' (i + 1) xs

/-- Reports from the scan that carries the state and follows failure links. -/
def searchFailure (pats : List (List α)) (text : List α) :
    List (List α × ℕ) :=
  searchFailureFrom pats [] 0 text

private theorem searchStatesFrom_eq {pats : List (List α)} :
    ∀ {xs w q : List α} {i : ℕ}, q = state pats w →
      searchStatesFrom pats q i xs = searchFrom pats w i xs := by
  intro xs
  induction xs with
  | nil => intro w q i _; rfl
  | cons x xs ih =>
      intro w q i h
      subst h
      simp only [searchStatesFrom, searchFrom]
      rw [← state_snoc, ih rfl]

/-- Carrying the state alone gives the same reports as recomputing it from the text. -/
theorem searchStates_eq (pats : List (List α)) (text : List α) :
    searchStates pats text = search pats text :=
  searchStatesFrom_eq (by simp)

private theorem searchFailureFrom_eq {pats : List (List α)} :
    ∀ {xs w q : List α} {i : ℕ}, q = state pats w →
      searchFailureFrom pats q i xs = searchFrom pats w i xs := by
  intro xs
  induction xs with
  | nil => intro w q i _; rfl
  | cons x xs ih =>
      intro w q i h
      subst h
      simp only [searchFailureFrom, searchFrom]
      rw [failureStep_refines (state_in_states pats w), ← state_snoc,
        ih rfl]

/-- Following failure links gives the same reports as the canonical scan. -/
theorem searchFailure_eq (pats : List (List α)) (text : List α) :
    searchFailure pats text = search pats text :=
  searchFailureFrom_eq (by simp)

/-- A pattern occurs ending at a position when it's a suffix of the text through that position. -/
def occursEndingAt (pat text : List α) (i : ℕ) : Prop :=
  i < text.length ∧ pat <:+ text.take (i + 1)

private theorem mem_searchFrom_iff {pats : List (List α)} :
    ∀ {xs w : List α} {i k : ℕ} {p : List α},
      (p, k) ∈ searchFrom pats w i xs ↔
        ∃ j, j < xs.length ∧ k = i + j ∧ p ∈ pats ∧ p ≠ [] ∧
          p <:+ state pats (w ++ xs.take (j + 1)) := by
  intro xs
  induction xs with
  | nil => simp [searchFrom]
  | cons x xs ih =>
      intro w i k p
      simp only [searchFrom, List.mem_append, List.mem_map,
        List.length_cons]
      constructor
      · rintro (⟨q, hq, hpair⟩ | hrec)
        · have hqp : q = p := congrArg Prod.fst hpair
          have hki : k = i := (congrArg Prod.snd hpair).symm
          subst hqp; subst hki
          have := List.mem_filter.mp hq
          exact ⟨0, by omega, by simp, this.1, (of_decide_eq_true this.2).1, by
            simpa using (of_decide_eq_true this.2).2⟩
        · rw [ih] at hrec
          obtain ⟨j, hj, hk, hp, hne, h⟩ := hrec
          refine ⟨j + 1, by omega, by omega, hp, hne, ?_⟩
          have e : w ++ (x :: xs).take (j + 1 + 1) =
              (w ++ [x]) ++ xs.take (j + 1) := by
            simp [List.take_succ_cons, List.append_assoc]
          rwa [e]
      · rintro ⟨j, hj, hk, hp, hne, h⟩
        cases j with
        | zero =>
            left
            refine ⟨p, ?_, by simp [hk]⟩
            apply List.mem_filter.mpr
            refine ⟨hp, by simp only [decide_eq_true_eq]; exact ⟨hne, by simpa using h⟩⟩
        | succ j =>
            right
            rw [ih]
            refine ⟨j, by omega, by omega, hp, hne, ?_⟩
            have e : w ++ (x :: xs).take (j + 1 + 1) =
                (w ++ [x]) ++ xs.take (j + 1) := by
              simp [List.take_succ_cons, List.append_assoc]
            rwa [e] at h

/-- **Canonical scan correctness.** The reports are exactly the nonempty pattern
occurrences, each at the position where it ends. -/
theorem search_correct (pats : List (List α)) (text : List α) :
    {r | r ∈ search pats text} =
      {r | r.1 ∈ pats ∧ r.1 ≠ [] ∧ occursEndingAt r.1 text r.2} := by
  ext ⟨p, i⟩
  simp only [search, Set.mem_ofPred_eq, occursEndingAt]
  rw [mem_searchFrom_iff]
  constructor
  · rintro ⟨j, hj, hk, hp, hne, h⟩
    have : i = j := by omega
    subst this
    exact ⟨hp, hne, hj, (pattern_suffix_state_iff hp).mp (by simpa using h)⟩
  · rintro ⟨hp, hne, hi, h⟩
    exact ⟨i, hi, by simp, hp, hne, by
      simpa using (pattern_suffix_state_iff hp).mpr h⟩

/-- The state-carrying scan reports exactly the nonempty pattern occurrences. -/
theorem searchStates_correct (pats : List (List α)) (text : List α) :
    {r | r ∈ searchStates pats text} =
      {r | r.1 ∈ pats ∧ r.1 ≠ [] ∧ occursEndingAt r.1 text r.2} := by
  rw [searchStates_eq]; exact search_correct pats text

/-- The failure-link scan reports exactly the nonempty pattern occurrences. -/
theorem searchFailure_correct (pats : List (List α)) (text : List α) :
    {r | r ∈ searchFailure pats text} =
      {r | r.1 ∈ pats ∧ r.1 ≠ [] ∧ occursEndingAt r.1 text r.2} := by
  rw [searchFailure_eq]; exact search_correct pats text

/-! ## Agreement with the specification -/

/-- **The executable state is the specified state.** -/
theorem state_eq_stateSpec (pats : List (List α)) (w : List α) :
    state pats w = stateSpec pats w := by
  symm
  rw [stateSpec_eq_iff]
  refine ⟨?_, state_suffix pats w, ?_⟩
  · have := state_in_states pats w
    rw [mem_states] at this
    rcases this with h | ⟨p, hp, hpre⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, hp, hpre⟩
  · intro s hs hsw
    rcases hs with rfl | ⟨p, hp, hpre⟩
    · simp
    · exact state_longest (by rw [mem_states]; exact Or.inr ⟨p, hp, hpre⟩) hsw

/-- **The failure-link scan reports exactly the specified reports.** -/
theorem searchFailure_correct_reportsSpec (pats : List (List α))
    (text : List α) (i : ℕ) (p : List α) :
    (p, i) ∈ searchFailure pats text ↔ ReportsSpec pats text i p := by
  have h := searchFailure_correct pats text
  have hmem : (p, i) ∈ searchFailure pats text ↔
      p ∈ pats ∧ p ≠ [] ∧ occursEndingAt p text i := by
    have : (p, i) ∈ {r | r ∈ searchFailure pats text} ↔
        (p, i) ∈ {r | r.1 ∈ pats ∧ r.1 ≠ [] ∧ occursEndingAt r.1 text r.2} := by
      rw [h]
    simpa using this
  rw [hmem]
  unfold ReportsSpec occursEndingAt
  constructor
  · rintro ⟨hp, hne, hi, h⟩
    exact ⟨hi, hp, hne, by
      rw [← state_eq_stateSpec]
      exact (pattern_suffix_state_iff hp).mpr h⟩
  · rintro ⟨hi, hp, hne, h⟩
    exact ⟨hp, hne, hi, h.trans (stateSpec_isSuffix pats _)⟩

/-- The canonical scan reports exactly the specified reports. -/
theorem search_correct_reportsSpec (pats : List (List α))
    (text : List α) (i : ℕ) (p : List α) :
    (p, i) ∈ search pats text ↔ ReportsSpec pats text i p := by
  rw [← searchFailure_eq]
  exact searchFailure_correct_reportsSpec pats text i p

end Cslib.Algorithms.Lean.StringMatching.AhoCorasick
