/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LatinSquareCompletionDefs

/-!
# PARTIAL LATIN SQUARE: ANOTHER COMPLETION: definitions

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletionWanted` use, moved here from
that module so that their proofs can import them from `CSLibExt`.

INSTANCE: an `n × n` partial Latin square `M` and a completion `L` of `M` to a Latin square.
QUESTION: does `M` have a completion to a Latin square different from `L`?

The matrix part reuses `LatinSquareCompletion`: `n` and `M`, row by row, with `0` for a missing
entry. A completion of `M` is a full `n × n` matrix `C` (entries in `1, …, n`) that agrees with
`M` on its nonzero entries and is a Latin square, expressed with
`LatinSquareCompletion.LatinSquareCompletionFeasible`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletion

open LatinSquareCompletion

/-- An instance: the size `n` and the partial Latin square `M` (`0` = missing entry), and the
given completion `L`. -/
abbrev PartialLatinSquareAnotherCompletionInstance :=
  LatinSquareCompletionInstance × List (List ℕ)

/-- The entry in row `r`, column `c` of a matrix given row by row (`0` outside it). -/
def entry (A : List (List ℕ)) (r c : ℕ) : ℕ := (A.getD r []).getD c 0

/-- `C` completes `M` to a Latin square: `C` is a full `n × n` matrix with entries in
`1, …, n`, it agrees with `M` on the nonzero entries of `M`, and it is a Latin square (as a full
matrix it is a yes-instance of `LATIN SQUARE COMPLETION`). -/
def IsCompletion (i : LatinSquareCompletionInstance) (C : List (List ℕ)) : Prop :=
  LatinSquareCompletion.WellFormed (i.1, C) ∧ (∀ r < i.1, ∀ c < i.1, entry C r c ≠ 0) ∧
    (∀ r < i.1, ∀ c < i.1, entry i.2 r c = 0 ∨ entry i.2 r c = entry C r c) ∧
    LatinSquareCompletionFeasible (i.1, C)

/-- Well-formedness: `(n, M)` is a well-formed `LATIN SQUARE COMPLETION` instance and `L`
completes `M`. -/
def WellFormed (i : PartialLatinSquareAnotherCompletionInstance) : Prop :=
  LatinSquareCompletion.WellFormed i.1 ∧ IsCompletion i.1 i.2

/-- `M` has a completion different from `L`. -/
def PartialLatinSquareAnotherCompletionFeasible
    (i : PartialLatinSquareAnotherCompletionInstance) : Prop :=
  ∃ C, IsCompletion i.1 C ∧ C ≠ i.2

open Classical in
/-- PARTIAL LATIN SQUARE: ANOTHER COMPLETION as a decision problem over bitstrings. -/
noncomputable def partialLatinSquareAnotherCompletionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PartialLatinSquareAnotherCompletionInstance) x with
  | some i => decide (WellFormed i ∧ PartialLatinSquareAnotherCompletionFeasible i)
  | none => false

/-- **Entries, unfolded.** For a list $A$ of lists of natural numbers and natural numbers $r$ and
$c$, `entry A r c` is the entry in position $c$ of the row in position $r$ of $A$, and $0$ when $A$
has no row $r$ or that row has no entry $c$.

Source: derived here. -/
theorem entry_eq_getD (A : List (List ℕ)) (r c : ℕ) : entry A r c = (A.getD r []).getD c 0 := by
  unfold entry
  rfl

/-- **Completions, unfolded.** For an instance $(n, M)$ of LATIN SQUARE COMPLETION and a list $C$
of lists of natural numbers, $C$ completes $M$ exactly when $(n, C)$ is a well-formed instance of
LATIN SQUARE COMPLETION, the entry $C_{rc}$ is nonzero for all $r, c < n$, the entry $M_{rc}$ is
$0$ or equal to $C_{rc}$ for all $r, c < n$, and $(n, C)$ is a feasible instance of LATIN SQUARE
COMPLETION. Here an entry outside the rows or columns of a matrix is taken to be $0$.

Source: derived here. -/
theorem isCompletion_iff (i : LatinSquareCompletionInstance) (C : List (List ℕ)) :
    IsCompletion i C ↔
      LatinSquareCompletion.WellFormed (i.1, C) ∧ (∀ r < i.1, ∀ c < i.1, entry C r c ≠ 0) ∧
        (∀ r < i.1, ∀ c < i.1, entry i.2 r c = 0 ∨ entry i.2 r c = entry C r c) ∧
        LatinSquareCompletionFeasible (i.1, C) := by
  unfold IsCompletion
  exact Iff.rfl

/-- **Well-formed instances, unfolded.** An instance $((n, M), L)$ of PARTIAL LATIN SQUARE: ANOTHER
COMPLETION is well formed exactly when $(n, M)$ is a well-formed instance of LATIN SQUARE
COMPLETION and $L$ completes $M$.

Source: derived here. -/
theorem wellFormed_iff (i : PartialLatinSquareAnotherCompletionInstance) :
    WellFormed i ↔ LatinSquareCompletion.WellFormed i.1 ∧ IsCompletion i.1 i.2 := by
  unfold WellFormed
  exact Iff.rfl

/-- **Feasible instances, unfolded.** An instance $((n, M), L)$ of PARTIAL LATIN SQUARE: ANOTHER
COMPLETION is feasible exactly when some list $C$ of lists of natural numbers completes $M$ and
differs from $L$.

Source: derived here. -/
theorem partialLatinSquareAnotherCompletionFeasible_iff
    (i : PartialLatinSquareAnotherCompletionInstance) :
    PartialLatinSquareAnotherCompletionFeasible i ↔ ∃ C, IsCompletion i.1 C ∧ C ≠ i.2 := by
  unfold PartialLatinSquareAnotherCompletionFeasible
  exact Iff.rfl

/-- **The decision problem, unfolded.** PARTIAL LATIN SQUARE: ANOTHER COMPLETION accepts a bitstring
$x$ exactly when $x$ decodes, under the canonical bitstring encoding, to an instance that is well
formed and feasible.

Source: derived here. -/
theorem partialLatinSquareAnotherCompletionDec_eq_true_iff (x : List Bool) :
    partialLatinSquareAnotherCompletionDec x = true ↔
      ∃ i, MetaMathlibExt.BitstringEncoding.bitDecode
          (α := PartialLatinSquareAnotherCompletionInstance) x = some i ∧
        WellFormed i ∧ PartialLatinSquareAnotherCompletionFeasible i := by
  unfold partialLatinSquareAnotherCompletionDec
  cases MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PartialLatinSquareAnotherCompletionInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletion
