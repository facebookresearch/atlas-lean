/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Computability.Languages.OmegaLanguage
public import Mathlib.Basic.Real.Basic

/-!
# Timed words and timed languages

A time sequence is a sequence of positive reals unbounded above, indexed from zero in Lean.
The strict convention requires strictly increasing stamps; the weak convention permits ties.
A timed word pairs a CSLib infinite word over a finite alphabet with a time sequence. A timed
language is a set of such words, and `untime` is its image under the letter projection.

## References

* Rajeev Alur and David L. Dill, *A theory of timed automata*, Theoretical Computer Science
  126(2), 1994, pp. 183–235, Definition 3.1, the remark following it, and Definition 3.3.
-/

@[expose] public section

namespace Cslib.Timed

/-- **Time sequence.** A sequence of strictly positive real stamps, indexed by `ℕ` and unbounded
above. Stamps are strictly increasing when `strict = true` (the default), and nondecreasing when
`strict = false`. Alur and Dill, Definition 3.1 and its following remark. -/
structure TimeSequence (strict : Bool := true) where
  /-- The real time of the event at index `n`, with `0` the first index. -/
  stamp : ℕ → ℝ
  /-- The first stamp, as well as every subsequent stamp, is strictly positive. -/
  positive : ∀ n, 0 < stamp n
  /-- Stamps increase strictly in the strict convention and weakly otherwise. -/
  ordered : if strict then StrictMono stamp else Monotone stamp
  /-- Some stamp exceeds any given real bound. -/
  unbounded : ∀ r : ℝ, ∃ n, r < stamp n

/-- **Timed word.** A CSLib infinite word over a finite alphabet paired with a time sequence of the
chosen strict or weak convention. Letter `n` occurs at stamp `n`. Alur and Dill, Definition 3.1. -/
structure TimedWord (α : Type*) [Finite α] (strict : Bool := true) where
  /-- The infinite sequence of letters. -/
  letters : ωSequence α
  /-- The positive, ordered and unbounded sequence of event times. -/
  time : TimeSequence strict

/-- **Timed language.** A set of timed words over a finite alphabet, all using the same strict or
weak time convention. Alur and Dill, Definition 3.1. -/
abbrev TimedLanguage (α : Type*) [Finite α] (strict : Bool := true) := Set (TimedWord α strict)

/-- **Untime.** Project a timed language over a finite alphabet onto its infinite words, discarding
all timestamps. An infinite word belongs to the result if it occurs with at least one timing in
`L`, under `L`'s chosen convention. Alur and Dill, Definition 3.3. -/
def untime {α : Type*} [Finite α] {strict : Bool} (L : TimedLanguage α strict) : ωLanguage α :=
  ωLanguage.ofSet (TimedWord.letters '' L)

/-- **Membership in Untime.** An infinite word `w` over a finite alphabet belongs to `untime L`
exactly when some time sequence `τ` of the chosen convention makes the pair `(w, τ)` a member of
`L`. -/
theorem mem_untime_iff {α : Type*} [Finite α] {strict : Bool} {L : TimedLanguage α strict}
    {w : ωSequence α} : w ∈ untime L ↔ ∃ τ : TimeSequence strict, TimedWord.mk w τ ∈ L := by
  change w ∈ TimedWord.letters '' L ↔ _
  constructor
  · rintro ⟨⟨v, τ⟩, h, hv⟩
    change v = w at hv
    subst v
    exact ⟨τ, h⟩
  · rintro ⟨τ, h⟩
    exact ⟨TimedWord.mk w τ, h, rfl⟩

end Cslib.Timed
