/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Motifs.AhoCorasick
public import CSLibExt.Algorithms.Lean.StringMatching.Occurrences
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Fintype.Prod

/-!
# Residues of contiguous pattern counts

**Count starts, not disjoint blocks.** Each occurrence has its own starting offset, and two
occurrences may share letters. Run a prefix matcher with the single keyword $u$. Whenever a
transition completes a copy of $u$, increment a modular counter without resetting the matcher.
Only prefixes of the fixed keyword can be states, so the alphabet itself need not be finite.

Source: Jeff Erickson, *Models of Computation*, Spring 2018,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>,
Lecture 3, Exercise 1(e), printed p. 21 (PDF p. 56), asks for a DFA for binary $0110$ parity.
Lecture 2, Exercise 4(g,h), printed p. 10 (PDF p. 33), asks for regular expressions for the
parity cases $010$ and $000$. Here we construct automata, not explicit regular expressions.
-/

@[expose] public section

namespace Cslib.Language

open Cslib.Algorithms.Lean.StringMatching
open Cslib.Bioinformatics.Motifs.AhoCorasick
open scoped Computability

variable {α : Type*}

-- Appending a letter introduces just one new possible end position. All shorter prefixes
-- have the same contents as before, regardless of which of them satisfy the test.
private theorem card_prefix_hits_snoc (P : List α → Prop) [DecidablePred P] (w : List α) (a : α) :
    ((Finset.Icc 1 (w ++ [a]).length).filter fun i => P ((w ++ [a]).take i)).card =
      ((Finset.Icc 1 w.length).filter fun i => P (w.take i)).card +
        if P (w ++ [a]) then 1 else 0 := by
  simp only [List.length_append, List.length_singleton]
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (Nat.le_add_left 1 w.length), Finset.filter_insert]
  have hs : (Finset.Icc 1 w.length).filter (fun i => P ((w ++ [a]).take i)) =
      (Finset.Icc 1 w.length).filter (fun i => P (w.take i)) := by
    apply Finset.filter_congr
    intro i hi
    rw [List.take_append_of_le_length (Finset.mem_Icc.mp hi).2]
  rw [hs, List.take_of_length_le (l := w ++ [a]) (by simp)]
  by_cases h : P (w ++ [a]) <;> simp [h]

variable [DecidableEq α] {m : ℕ}

private theorem length_occurrences_eq_visits (u w : List α) :
    (occurrences u w).length = (if u = [] then 1 else 0) +
      ((Finset.Icc 1 w.length).filter fun i => u <:+ ((automaton [u]).eval (w.take i)).1).card := by
  by_cases hu : u = []
  · subst u
    simp [occurrences_nil, Nat.add_comm]
  · simpa [hu] using ((automaton_counts_keyword_occurrences [u]).2.2 u (by simp) hu w).2

/-- **Occurrence-counter automaton.** Pair the prefix matcher for $u$ with a counter in
$\mathbb Z/m\mathbb Z$. Count a hit whenever the next matcher state ends in $u$; the state
is retained even after a hit. For the empty pattern, count the initial boundary as well.
The target counter value is $r$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, Exercise 1(e),
printed p. 21 (PDF p. 56),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The requested DFA is for binary $0110$ parity; the modular construction here is general. -/
def occurrenceCountDFA (u : List α) (r : ZMod m) : DFA α (State [u] × ZMod m) where
  start := ((automaton [u]).start, if u = [] then 1 else 0)
  step q a :=
    let next := (automaton [u]).step q.1 a
    (next, q.2 + if u <:+ next.val then 1 else 0)
  accept := {q | q.2 = r}

/-- **State after reading a word.** On input $w$, the first component is the single-keyword
matcher state. The second is the length of the list of matching offsets, reduced modulo $m$.
A match at one offset does not exclude matches at nearby offsets.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, Exercise 1(e),
printed p. 21 (PDF p. 56),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise concerns binary $0110$ parity; the invariant for arbitrary patterns is proved here. -/
theorem eval_occurrenceCountDFA (u : List α) (r : ZMod m) (w : List α) :
    (occurrenceCountDFA u r).eval w =
      ((automaton [u]).eval w, ((occurrences u w).length : ZMod m)) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [occurrenceCountDFA, length_occurrences_eq_visits, apply_ite (Nat.cast : ℕ → ZMod m)]
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, ih]
    apply Prod.ext
    · exact ((automaton [u]).eval_append_singleton w a).symm
    · change ((occurrences u w).length : ZMod m) +
          (if u <:+ ((automaton [u]).step ((automaton [u]).eval w) a).val then 1 else 0) =
          ((occurrences u (w ++ [a])).length : ZMod m)
      rw [← DFA.eval_append_singleton, length_occurrences_eq_visits u w,
        length_occurrences_eq_visits u (w ++ [a]),
        card_prefix_hits_snoc (fun x => u <:+ ((automaton [u]).eval x).val) w a]
      push_cast
      split <;> simp_all [add_assoc]

/-- **Regularity of occurrence-count residues.** For a pattern $u$ over any alphabet with
decidable equality and $m>0$, the words whose number of contiguous copies of $u$ lies in a
fixed residue class $r$ modulo $m$ form a regular language. All matching offsets count,
including overlaps. For $u$ empty there are $|w|+1$ offsets in a word $w$, by
`Cslib.Algorithms.Lean.StringMatching.occurrences_nil`.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, Exercise 1(e),
printed p. 21 (PDF p. 56),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for binary $0110$ parity; arbitrary patterns and residues are treated here. -/
theorem isRegular_occurrenceCountResidue [NeZero m] (u : List α) (r : ZMod m) :
    Language.IsRegular {w : List α | ((occurrences u w).length : ZMod m) = r} := by
  apply Language.isRegular_iff.mpr
  refine ⟨_, inferInstance, occurrenceCountDFA u r, ?_⟩
  ext w
  change ((occurrenceCountDFA u r).eval w).2 = r ↔ ((occurrences u w).length : ZMod m) = r
  rw [eval_occurrenceCountDFA]

/-- **Parity of binary substring counts.** For each pattern $0110$, $010$, and $000$, the
binary words in which it occurs at an even number of starting positions form a regular language.

Source: Jeff Erickson, *Models of Computation*, Spring 2018,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>,
Lecture 3, Exercise 1(e), printed p. 21 (PDF p. 56), for the $0110$ DFA; Lecture 2,
Exercise 4(g,h), printed p. 10 (PDF p. 33), for the $010$ and $000$ regular-expression problems.
These are DFA specializations of the general theorem here, not explicit regular expressions. -/
theorem isRegular_evenBinaryOccurrenceCounts :
    (Language.IsRegular {w : List (Fin 2) | Even (occurrences [0, 1, 1, 0] w).length}) ∧
    (Language.IsRegular {w : List (Fin 2) | Even (occurrences [0, 1, 0] w).length}) ∧
    (Language.IsRegular {w : List (Fin 2) | Even (occurrences [0, 0, 0] w).length}) := by
  have parity (u : List (Fin 2)) : Language.IsRegular {w | Even (occurrences u w).length} := by
    simpa only [ZMod.natCast_eq_zero_iff_even] using isRegular_occurrenceCountResidue u (0 : ZMod 2)
  exact ⟨parity _, parity _, parity _⟩

end Cslib.Language
