/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.Basic

/-!
# LZ77 factorizations

Earlier occurrences of a phrase in a text, factorizations of a text into nonempty phrases that are
single letters or copies from an earlier start, and greedy factorizations, which take at each
phrase start a longest prefix with an earlier occurrence, or the next letter when there is none.
Starts are zero-based, and earlier occurrences are matched against the entire text, allowing
overlap.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.LZ77

/-- A phrase has an occurrence whose zero-based start is strictly earlier than `start`.
The source need not end before `start` or begin at a phrase boundary. -/
def EarlierOccurrence {α : Type*} (text phrase : List α) (start : ℕ) : Prop :=
  ∃ source : ℕ, source < start ∧ StringMatching.MatchAt phrase text source

/-- A factorization into nonempty phrases, each a singleton or a copy from an earlier start. -/
def IsFactorization {α : Type*} (text : List α) (phrases : List (List α)) : Prop :=
  phrases.flatten = text ∧
    ∀ i : Fin phrases.length,
      phrases[i] ≠ [] ∧
        (phrases[i].length = 1 ∨
          EarlierOccurrence text phrases[i] (phrases.take i.val).flatten.length)

/-- At each phrase start, if a nonempty prefix has an earlier occurrence, take a longest such
prefix; otherwise take the next symbol. -/
def IsGreedyFactorization {α : Type*} (text : List α) (phrases : List (List α)) : Prop :=
  IsFactorization text phrases ∧
    ∀ i : Fin phrases.length,
      let start := (phrases.take i.val).flatten.length
      let phrase := phrases[i]
      (EarlierOccurrence text phrase start ∧
        ∀ candidate : List α, StringMatching.MatchAt candidate text start →
          EarlierOccurrence text candidate start → candidate.length ≤ phrase.length) ∨
      (phrase.length = 1 ∧
        ∀ candidate : List α, StringMatching.MatchAt candidate text start →
          candidate ≠ [] → ¬EarlierOccurrence text candidate start)

end Cslib.Algorithms.Lean.LZ77
