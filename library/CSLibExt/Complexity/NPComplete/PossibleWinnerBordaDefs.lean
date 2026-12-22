/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Defs.Unbundled

/-!
# POSSIBLE WINNER for Borda: definitions

The definitions that the statements of `WantedExt.Complexity.NPComplete.PossibleWinnerBordaWanted`
use, moved here unchanged so that their proofs can import them. The module docstring of
`WantedExt.Complexity.NPComplete.PossibleWinnerBordaWanted` states the problem and the encoding
conventions that these definitions follow.

Source:
L. Xia and V. Conitzer, "Determining possible and necessary winners given partial orders",
Journal of Artificial Intelligence Research 41 (2011), 25-67, doi:10.1613/jair.3186
(arXiv:1401.3876), Section 2 (Borda), Definitions 1-2 (extensions, possible winner) and
Theorem 1 (possible winner is NP-complete for positional scoring rules including Borda);
N. Betzler and B. Dorn, "Towards a dichotomy for the possible winner problem in elections based
on scoring rules", Journal of Computer and System Sciences 76 (2010), 812-836,
doi:10.1016/j.jcss.2010.04.002.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PossibleWinnerBorda

/-- An instance: the alternatives `C`, one list of pairs `(a, b)` per voter, each pair read as
`a ≻ b`, and the alternative `c`. The raw lists are arbitrary; `WellFormed` requires each
voter's pairs to name alternatives and to form a strict partial order. -/
abbrev PossibleWinnerBordaInstance := List ℕ × List (List (ℕ × ℕ)) × ℕ

/-- The voters of the instance, `Fin n` for the `n` listed pair lists, one per voter. -/
abbrev Voter (i : PossibleWinnerBordaInstance) : Type := Fin i.2.1.length

/-- Voter `v`'s relation read from its pairs: `a ≻ b` when `(a, b)` is listed. `WellFormed`
requires it to be a strict partial order. -/
def Pref (i : PossibleWinnerBordaInstance) (v : Voter i) (a b : ℕ) : Prop :=
  (a, b) ∈ i.2.1.get v

/-- The Borda score of `a` when voter `v` casts the linear order `P v`: the sum over the votes of
`m - 1 - (position of a)`, for `m = |C|` alternatives, with truncated subtraction. An alternative
missing from a vote has that vote's length as its position. -/
def bordaScore (i : PossibleWinnerBordaInstance) (P : Voter i → List ℕ) (a : ℕ) : ℕ :=
  ∑ v, (i.1.length - 1 - (P v).idxOf a)

/-- Well-formedness of an instance: the alternatives are distinct, `c` is an alternative, every
listed pair names two alternatives, and every voter's pairs form a strict partial order. -/
def WellFormed (i : PossibleWinnerBordaInstance) : Prop :=
  i.1.Nodup ∧ i.2.2 ∈ i.1 ∧ (∀ O ∈ i.2.1, ∀ q ∈ O, q.1 ∈ i.1 ∧ q.2 ∈ i.1) ∧
    ∀ v, IsStrictOrder ℕ (Pref i v)

/-- Some profile `P` of rankings makes `c` the unique Borda winner: each `P v` is a permutation of
the list `C`, ranks `a` before `b` whenever voter `v` lists the pair `(a, b)` (positions are
`List.idxOf`, which gives an element missing from `P v` the length of `P v`), and gives `c` a
higher Borda score than every other alternative of `C`. In a well-formed instance the
alternatives are distinct, so each `P v` is a linear order of them, the listed pairs form a strict
partial order that `P v` extends, and `c` is an alternative. -/
def PossibleWinnerBordaFeasible (i : PossibleWinnerBordaInstance) : Prop :=
  ∃ P : Voter i → List ℕ, (∀ v, (P v).Perm i.1) ∧
    (∀ v a b, Pref i v a b → (P v).idxOf a < (P v).idxOf b) ∧
    ∀ a ∈ i.1, a ≠ i.2.2 → bordaScore i P a < bordaScore i P i.2.2

open Classical in
/-- POSSIBLE WINNER for Borda as a decision problem over bitstrings. -/
noncomputable def possibleWinnerBordaDec : MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  fun x =>
    match MetaMathlibExt.BitstringEncoding.bitDecode (α := PossibleWinnerBordaInstance) x with
    | some i => decide (WellFormed i ∧ PossibleWinnerBordaFeasible i)
    | none => false

end MetaMathlibExt.Complexity.NPComplete.PossibleWinnerBorda
