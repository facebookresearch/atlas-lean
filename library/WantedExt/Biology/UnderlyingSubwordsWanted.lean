/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.IrredundantCommonSubwords
public import Domains.Biology.ComputationalBiology.IrredundantCommonSubwords.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Underlying subwords and the underlying approach distance

Comin and Verzotto compare two strings `s₁` and `s₂`, here lists over a type `α` with decidable
equality, through the irredundant common subwords of the module
`Domains.Biology.ComputationalBiology.IrredundantCommonSubwords` (`I_{s₁, s₂}`,
`irredundantSubwords s₁ s₂`). Positions are counted from `0`. An occurrence of a word `w` in a
string `s` at the position `k` is `MatchAt w s k`; its interval is `[k, k + |w| - 1]`, written
`Set.Ico k (k + |w|)`. The first string is `s₁` and the second `s₂`; `sourceString s₁ s₂` selects
one by a `Bool` (`false` for `s₁`).

* `HasPriority s w w'`: `w → w'`, the priority of `w` over `w'`, where first occurrences are
  taken in `s`; in the source's order for `U_{s₁, s₂}` this is `s = s₁`.
* `IsTied s w l w' l'` and `IsUntied s w l w' l'`: the occurrence `l` of `w` is tied to, or
  untied from, the occurrence `l'` of `w'`.
* `IsUntiedOccurrenceFamily s₁ s₂ U T`: `T c w l` holds exactly for the untied occurrences `l` of
  the words `w ∈ U` in the string `c` (that is, occurrences untied from all the untied
  occurrences of the other words of `U`).
* `IsUnderlying s₁ s₂ U` (Definition 2): `U` is an underlying set of subwords.
* `underlyingSubwords s₁ s₂`, `untiedOccurrences s₁ s₂ c w`, `untiedCount s₁ s₂ w`: the
  underlying set `U_{s₁, s₂}`, the untied occurrences of its members, and `h_w^{s₁}`.
* `UA s₁ s₂`, `UABar s₁ s₂`, `dUA s₁ s₂`: `UA(s₁, s₂)`, `UA̅(s₁, s₂)` and `d_UA(s₁, s₂)`.

## What is stated

The statements are `priority_strictTotalOrder` (the priority is a strict order, under which any two
distinct subwords of a string are comparable), `exists_unique_untiedOccurrenceFamily` (the untied
occurrences of a finite set of words are well defined), `exists_unique_isUnderlying` (for all `s₁`
and `s₂`, exactly one set of words meets the conditions of Definition 2), `UA_self`,
`UABar_self`, `dUA_self` (`UA(s₁, s₁) = (|s₁| + 1) / 2`, `UA̅(s₁, s₁) = 0`, `d_UA(s, s) = 0`) and
`dUA_comm` (swapping the inputs preserves the distance).

## Conventions

* The page does not specify the input used to break ties. All irredundant common words occur in
  `s₁`, so we follow the source and rank by their earliest positions in `s₁`; `HasPriority`
  accepts an explicit input.
* Occurrences in different sequences never overlap, since an overlap compares the positions
  of two intervals inside one sequence; the tie is tested on the untied occurrences of the same
  sequence only.
* The definition of the untied occurrences of the words of a set `U` is circular as printed: to
  decide which occurrences of one word are untied, one must already know this for the remaining
  words. It is the equation of `IsUntiedOccurrenceFamily`; `exists_unique_untiedOccurrenceFamily`
  states that it has exactly one solution, found by processing the words of `U` in priority order.
  The tie relation is defined only for distinct words: two occurrences of the same word are never
  tied.
* Lean's conventions `x / 0 = 0`, `Real.logb 4 0 = 0` apply where the page leaves a quantity
  undefined: for an empty string, or when `UA(s₁, s₂) = 0` (no common subword). `UA_self` assumes
  `s ≠ []`, since `UA [] [] = 0` by these conventions; `UABar_self` and `dUA_self` hold for the
  empty string by them as well.
* The `choice`-based definitions `underlyingSubwords` and `untiedOccurrences` are specified by
  `exists_unique_isUnderlying` and `exists_unique_untiedOccurrenceFamily`: by them, `U_{s₁, s₂}`
  is the unique `U` with `IsUnderlying s₁ s₂ U`.

## Not stated

The page makes three further claims, which are not stated here.

* **Disjointness of the untied occurrences**: the page claims that no position of a string lies in
  two different untied occurrences of words of `U_{s₁, s₂}`, and concludes that the lengths of
  these occurrences add up to no more than the length of the string. This is false as printed.
  Occurrences of the same word are never tied (the page defines ties between distinct subwords), so
  two overlapping occurrences of one word can both be untied. For `s₁ = aaa` and `s₂ = aa`:
  `I_{s₁, s₂} = {aa}` (the word `a` is covered at each of its occurrences), so `U_{s₁, s₂} = {aa}`,
  and `aa` has the two untied occurrences at positions `0` and `1` of `s₁`, which overlap and have
  total length `4 > 3 = |s₁|` (also `h_{aa}^{s₁} = 2`, `UA(aaa, aa) = 2 · 3 / 3 = 2`). Within
  either string, untied occurrences of distinct words of `U` are indeed pairwise non-overlapping.
  The source's algorithm, which marks covered positions in a boolean vector, treats an occurrence
  overlapping an earlier untied occurrence of the same word as covered, a rule the printed
  definition does not contain, so no repaired statement is made here.
* **The complexity bound** (`O((m + n) log min{m, n} log log min{m, n})` time and `O(m + n)` space
  given the generalized suffix tree): the page names no machine model or algorithm (the
  weighted-ancestor queries and the per-position re-examination count are only sketched), so no
  exact statement is available.
* **The growth of `d_UA` for less and less similar sequences** and **the treatment of inversions
  and complements by matching `s₁` against the concatenation of `s₂` with its reverse and its
  complement**: the first is not a mathematical statement, and the second describes a method whose
  exact procedure the page does not give.

## References

* M. Comin and D. Verzotto, *Alignment-free phylogeny of whole genomes using underlying subwords*,
  Algorithms for Molecular Biology 7 (2012) 34, <https://doi.org/10.1186/1748-7188-7-34>
  (PMC3549825): Methods, sections Underlying subwords (the priority rule, tied and untied
  occurrences, Definition 2), Efficient computation of underlying subwords (the priority ranking by
  length and first occurrence in `s₁`), and A distance-like measure based on underlying subwords
  (`UA`, `UA̅`, `d_UA`). The source's priority rule prints `|w| ≥ |w'|` for its first condition; the
  page, and `HasPriority`, take `|w| > |w'|`, which makes the second condition (equal lengths,
  compared by first occurrence) a strict total order.
-/

@[expose] public section

namespace WantedExt.Biology.UnderlyingSubwordsWanted

open scoped List

open Cslib.Algorithms.Lean.StringMatching (MatchAt occurrences)
open Domains.Biology.ComputationalBiology.IrredundantCommonSubwords
open WantedExt.Biology.IrredundantCommonSubwordsWanted (sourceString)

variable {α : Type*} [DecidableEq α]

/-- **First occurrence.** For lists `s` and `w`, the position of the first occurrence of `w` in
`s` (positions counted from `0`), and `0` when `w` does not occur in `s`; `occurrences w s` lists
the positions in increasing order.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Underlying subwords (the first
occurrence of a subword, used in the priority rule). -/
def firstOccurrence (s w : List α) : ℕ :=
  (occurrences w s).headD 0

/-- **Priority.** For lists `s`, `w` and `w'`, `HasPriority s w w'` says that `w` has priority over
`w'` (`w → w'`): `w ≠ w'`, and either `|w| > |w'|`, or `|w| = |w'|` and the first occurrence of `w`
in `s` precedes that of `w'`. The first occurrences are taken in `s`, which is `s₁` for the
underlying set `U_{s₁, s₂}`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Underlying subwords (the priority
rule `w → w'`; the source prints `|w| ≥ |w'|` where this declaration has `|w| > |w'|`), and
Efficient computation of underlying subwords (ranking by length and first occurrence in `s₁`). -/
def HasPriority (s w w' : List α) : Prop :=
  w ≠ w' ∧ (w'.length < w.length ∨
    (w.length = w'.length ∧ firstOccurrence s w < firstOccurrence s w'))

/-- **Tied occurrences.** For lists `s`, `w` and `w'` and positions `l` and `l'`, the occurrence `l`
of `w` is tied to the occurrence `l'` of `w'` when the intervals `[l, l + |w| - 1]` and
`[l', l' + |w'| - 1]` intersect and `w' → w` (`HasPriority s w' w`, so `w ≠ w'`). The positions are
those of occurrences in one sequence; the declaration does not test that `w` and `w'` occur
there. The priority is taken with respect to `s`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Underlying subwords (an
occurrence `l` of `w` is tied to an occurrence `l'` of `w'`). -/
def IsTied (s w : List α) (l : ℕ) (w' : List α) (l' : ℕ) : Prop :=
  (Set.Ico l (l + w.length) ∩ Set.Ico l' (l' + w'.length)).Nonempty ∧ HasPriority s w' w

/-- **Untied occurrences.** For lists `s`, `w` and `w'` and positions `l` and `l'`, the occurrence
`l` of `w` is untied from the occurrence `l'` of `w'` when it is not tied to it
(`IsTied s w l w' l'`).

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Underlying subwords (the case
in which the occurrence `l` of `w` is not tied to the occurrence `l'` of `w'`). -/
def IsUntied (s w : List α) (l : ℕ) (w' : List α) (l' : ℕ) : Prop :=
  ¬ IsTied s w l w' l'

/-- **The untied occurrences of a set of words.** For lists `s₁` and `s₂`, a finite set `U` of
words and a predicate `T`, `T c w l` holds exactly for the untied occurrences of the words of `U`:
`T c w l` says that `w ∈ U`, that `w` occurs at the position `l` of the string `c` (`false` for
`s₁`, `true` for `s₂`, as in `sourceString`) and that this occurrence is untied from every
`T`-occurrence `l'` in the same string of every other word `w' ∈ U`. Priorities are taken in `s₁`,
as in the underlying set `U_{s₁, s₂}`. The definition is the circular one of the source, written
as an equation for `T`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Underlying subwords (Definition 2,
where each occurrence of a word of `U` is tested against the untied ones of the rest of `U`). -/
def IsUntiedOccurrenceFamily (s₁ s₂ : List α) (U : Finset (List α))
    (T : Bool → List α → ℕ → Prop) : Prop :=
  ∀ c w l, T c w l ↔ (w ∈ U ∧ MatchAt w (sourceString s₁ s₂ c) l ∧
    ∀ w' ∈ U, w' ≠ w → ∀ l', T c w' l' → IsUntied s₁ w l w' l')

/-- **Underlying subwords (Definition 2).** For lists `s₁` and `s₂` and a finite set `U` of lists,
`IsUnderlying s₁ s₂ U` says that `U ⊆ I_{s₁, s₂}` (`irredundantSubwords s₁ s₂`) and, for the
untied occurrences `T` of the words of `U` (`IsUntiedOccurrenceFamily s₁ s₂ U T`, which has exactly
one solution by `exists_unique_untiedOccurrenceFamily`): (i) every `w ∈ U` has an untied occurrence
in `s₁` and one in `s₂`, and (ii) no `w ∈ I_{s₁, s₂} \ U` has an occurrence in `s₁` and an
occurrence in `s₂`, each untied from all the untied occurrences, in the same string, of all the
words of `U`. Priorities are taken in `s₁`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Underlying subwords
(Definition 2, conditions (i) and (ii), which require a surviving hit in each string). -/
def IsUnderlying (s₁ s₂ : List α) (U : Finset (List α)) : Prop :=
  U ⊆ irredundantSubwords s₁ s₂ ∧
    ∃ T : Bool → List α → ℕ → Prop, IsUntiedOccurrenceFamily s₁ s₂ U T ∧
      (∀ w ∈ U, (∃ l, T false w l) ∧ ∃ l, T true w l) ∧
      ¬ ∃ w ∈ irredundantSubwords s₁ s₂ \ U,
        (∃ l, MatchAt w s₁ l ∧ ∀ w' ∈ U, ∀ l', T false w' l' → IsUntied s₁ w l w' l') ∧
        ∃ l, MatchAt w s₂ l ∧ ∀ w' ∈ U, ∀ l', T true w' l' → IsUntied s₁ w l w' l'

/-- **The underlying set.** For lists `s₁` and `s₂`, the set `U_{s₁, s₂}` of underlying subwords,
chosen among the sets with `IsUnderlying s₁ s₂ U`; by `exists_unique_isUnderlying` there is exactly
one.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Underlying subwords (Definition 2
and the sentence on existence and uniqueness). -/
noncomputable def underlyingSubwords (s₁ s₂ : List α) : Finset (List α) :=
  Classical.epsilon (IsUnderlying s₁ s₂)

/-- **The untied occurrences of the underlying subwords.** For lists `s₁` and `s₂`, the untied
occurrences of the words of `U_{s₁, s₂}` (`underlyingSubwords s₁ s₂`): the predicate `T` with
`IsUntiedOccurrenceFamily s₁ s₂ (underlyingSubwords s₁ s₂) T`, chosen among them; by
`exists_unique_untiedOccurrenceFamily` there is exactly one.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Underlying subwords (Definition 2,
untied occurrences). -/
noncomputable def untiedOccurrences (s₁ s₂ : List α) : Bool → List α → ℕ → Prop :=
  Classical.epsilon (IsUntiedOccurrenceFamily s₁ s₂ (underlyingSubwords s₁ s₂))

/-- **Number of untied occurrences.** For lists `s₁`, `s₂` and `w`, the number `h_w^{s₁}` of
untied occurrences of `w` in `s₁` (the first string, `false`), among those of the words of
`U_{s₁, s₂}`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, A distance-like measure based on
underlying subwords (the number `h_w^{s₁}` of untied occurrences of `w` in `s₁`). -/
noncomputable def untiedCount (s₁ s₂ w : List α) : ℕ :=
  {l | untiedOccurrences s₁ s₂ false w l}.ncard

/-- **The score `UA(s₁, s₂)`.** For lists `s₁` and `s₂` with `n = |s₁|`, the real number
`(1 / n) ∑_{w ∈ U_{s₁, s₂}} h_w^{s₁} |w| (|w| + 1) / 2`; it is `0` for `s₁ = []` (Lean's
convention `x / 0 = 0`).

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, A distance-like measure based on
underlying subwords (the score `UA(s₁, s₂)`). -/
noncomputable def UA (s₁ s₂ : List α) : ℝ :=
  (∑ w ∈ underlyingSubwords s₁ s₂,
    (untiedCount s₁ s₂ w : ℝ) * ((w.length : ℝ) * (w.length + 1) / 2)) / s₁.length

/-- **The corrected score `UA̅(s₁, s₂)`.** For lists `s₁` and `s₂`, the real number
`log₄ |s₂| / UA(s₁, s₂) - 2 log₄ |s₁| / (|s₁| + 1)`, with Lean's conventions `x / 0 = 0` and
`log₄ 0 = 0` where the page is undefined (an empty string, or `UA(s₁, s₂) = 0`).

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, A distance-like measure based on
underlying subwords (the display defining `UA̅`, the second of the three displayed formulas). -/
noncomputable def UABar (s₁ s₂ : List α) : ℝ :=
  Real.logb 4 s₂.length / UA s₁ s₂ - 2 * Real.logb 4 s₁.length / (s₁.length + 1)

/-- **The underlying approach distance `d_UA(s₁, s₂)`.** For lists `s₁` and `s₂`, the mean
`(UA̅(s₁, s₂) + UA̅(s₂, s₁)) / 2`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, A distance-like measure based on
underlying subwords (the display defining `d_UA`, the last of the three displayed formulas). -/
noncomputable def dUA (s₁ s₂ : List α) : ℝ :=
  (UABar s₁ s₂ + UABar s₂ s₁) / 2

/-- **The priority is a total order.** For a list `s`, the priority `HasPriority s` is transitive
and asymmetric, and any two distinct infixes (subwords) of `s` are comparable; the first
occurrences are taken in `s`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Underlying subwords (the
remark that the priority rule makes any two distinct subwords comparable). -/
public theorem_wanted priority_strictTotalOrder (s : List α) :
    (∀ a b c : List α, HasPriority s a b → HasPriority s b c → HasPriority s a c) ∧
    (∀ a b : List α, HasPriority s a b → ¬ HasPriority s b a) ∧
    (∀ a b : List α, a <:+: s → b <:+: s → a ≠ b →
      HasPriority s a b ∨ HasPriority s b a)

/-- **The untied occurrences of a finite set of words are well defined.** For lists `s₁` and `s₂`
and a finite set `U` of lists, there is exactly one predicate `T` with
`IsUntiedOccurrenceFamily s₁ s₂ U T`: the equation defining the untied occurrences of the words of
`U`, with priorities taken in `s₁`, has a unique solution.

Source: The source does not prove this statement; it is derived from the source's definition of
priority, tied and untied occurrences (M. Comin and D. Verzotto, "Alignment-free phylogeny of whole
genomes using underlying subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods,
Underlying subwords, Definition 2 and the sentence on the selection by priority in the
subsection Efficient computation of underlying subwords). -/
public theorem_wanted exists_unique_untiedOccurrenceFamily (s₁ s₂ : List α)
    (U : Finset (List α)) :
    ∃! T : Bool → List α → ℕ → Prop, IsUntiedOccurrenceFamily s₁ s₂ U T

/-- **The underlying set exists and is unique.** For lists `s₁` and `s₂`, there is exactly one
finite set `U` of lists with `IsUnderlying s₁ s₂ U`, so that `underlyingSubwords s₁ s₂` is the
underlying set `U_{s₁, s₂}`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Underlying subwords (the
sentence on existence and uniqueness; the source refers to its reference for underlying patterns
for the proof). -/
public theorem_wanted exists_unique_isUnderlying (s₁ s₂ : List α) :
    ∃! U : Finset (List α), IsUnderlying s₁ s₂ U

/-- **The score of a string against itself.** For a nonempty list `s`, `UA(s, s) = (|s| + 1) / 2`
(for `s = []`, `UA [] [] = 0` by the convention `x / 0 = 0`).

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, A distance-like measure based on
underlying subwords (the correction term uses `UA(s₁, s₁) = (|s₁| + 1) / 2`). -/
public theorem_wanted UA_self (s : List α) (hs : s ≠ []) : UA s s = (s.length + 1) / 2

/-- **The corrected score of a string against itself vanishes.** For a list `s`, `UA̅(s, s) = 0`;
for `s = []` this holds by the conventions `x / 0 = 0` and `log₄ 0 = 0`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, A distance-like measure based on
underlying subwords (the correction term makes the measure vanish for `s₁ = s₂`). -/
public theorem_wanted UABar_self (s : List α) : UABar s s = 0

/-- **The distance of a string to itself vanishes.** For a list `s`, `d_UA(s, s) = 0`; for `s = []`
this holds by the conventions `x / 0 = 0` and `log₄ 0 = 0`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, A distance-like measure based on
underlying subwords (the correction term ensures that `d_UA(s, s) = 0` always holds). -/
public theorem_wanted dUA_self (s : List α) : dUA s s = 0

/-- **Symmetry of the distance.** For lists `s₁` and `s₂`, `d_UA(s₁, s₂) = d_UA(s₂, s₁)`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, A distance-like measure based on
underlying subwords (where `d_UA` is introduced as symmetric in the two strings). -/
public theorem_wanted dUA_comm (s₁ s₂ : List α) : dUA s₁ s₂ = dUA s₂ s₁

end WantedExt.Biology.UnderlyingSubwordsWanted
